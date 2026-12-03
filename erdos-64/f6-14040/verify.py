from collections import deque, Counter
from pathlib import Path
import subprocess
raw=Path(__file__).with_name('base.g6').read_bytes()
assert raw.startswith(b'~')
n=sum((raw[i]-63)<<(6*(3-i)) for i in range(1,4))
assert n==936
assert subprocess.check_output(['git','hash-object','--stdin'],input=raw).strip()==b'ba62a0fafeb60306776c113c9705d12115f50ed4'
G=[[] for _ in range(n)]
q=0
for j in range(1,n):
 for i in range(j):
  if (raw[4+q//6]-63)>>(5-q%6)&1:
   G[i].append(j);G[j].append(i)
  q+=1
assert all(v==sorted(set(v)) and len(v)==3 and i not in v for i,v in enumerate(G))
cyc=[0]; seen={0}
while (vs := [v for v in G[cyc[-1]] if v not in seen]):
 cyc.append(vs[0]);seen.add(vs[0])
cyc=cyc[min(cyc.index(w) for w in G[cyc[-1]]):]
f={u:cyc[(k+1)%len(cyc)] for k,u in enumerate(cyc)}
rank=dict.fromkeys(cyc,0)
Q=deque(cyc)
while Q:
 u=Q.popleft()
 for v in G[u]:
  if v not in f:
   f[v]=u;rank[v]=rank[u]+1;Q.append(v)
assert len(f)==n and len(cyc)==312 and max(rank.values())==6
for u in range(n):
 assert f[u] in G[u]
 if rank[u]:
  assert rank[f[u]]<rank[u]
 else:
  assert f[u]==cyc[(cyc.index(u)+1)%len(cyc)]
def flood(u,p,d):
 ans={u}
 if d:
  for v in G[u]:
   if v!=p:ans.update(flood(v,u,d-1))
 return ans
for u in range(n):
 for v in G[u]:
  if u<v: assert not (flood(u,v,7)&flood(v,u,7)), (u,v)
# Independent simple-cycle enumeration. Statistics are not required by certificate above.
mins=Counter()
def dfs(u,walk,S):
 v=walk[-1]
 if len(walk)==16:
  if u in G[v] and walk[1]<v:
   a=sum(f[w] not in (walk[k-1],walk[(k+1)%16]) for k,w in enumerate(walk))
   assert a>0; mins[a]+=1
  return
 for w in G[v]:
  if w>u and w not in S:
   S.add(w);walk.append(w);dfs(u,walk,S);walk.pop();S.remove(w)
if __name__=='__main__':
 for u in range(n): dfs(u,[u],{u})
 assert sum(mins.values())==6786 and mins[1]==9
 print(n, sum(map(len,G))//2,'edges; directed cycle',len(cyc),'max rank',max(rank.values()),'escape counts',sorted(mins.items()))
