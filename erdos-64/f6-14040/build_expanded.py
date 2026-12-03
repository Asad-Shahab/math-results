"""Reconstruct the exact 14,040-vertex graph and find a simple 128-cycle."""
import argparse
from itertools import pairwise
from verify import G, n, f

P=[14,7,0]
H7=[(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
H=H7+[(u+7,v+7) for u,v in H7]+[(1,8),(2,14),(14,9)]
adj=[[] for _ in range(15)]
for a,b in H: adj[a].append(b);adj[b].append(a)
ports=[dict(zip([f[u]] + [v for v in G[u] if v!=f[u]],P)) for u in range(n)]
edges=[(15*u+a,15*u+b) for u in range(n) for a,b in H]
edges.extend((15*u+ports[u][v],15*v+ports[v][u]) for u in range(n) for v in G[u] if u<v)
E={tuple(sorted(e)) for e in edges}
assert len(E)==len(edges)==21060
deg=[0]*(15*n)
for u,v in E:
 assert u!=v
 deg[u]+=1;deg[v]+=1
assert set(deg)=={3}

def all_lengths(a,b):
 result={}
 def dfs(path,used):
  if path[-1]==b:
   result.setdefault(len(path),path);return
  for x in adj[path[-1]]:
   if x not in used:dfs(path+[x],used|{x})
 dfs([a],{a})
 return result
paths={(a,b):all_lengths(a,b) for a in P for b in P if a!=b}
assert [min(paths[k])-1 for k in [(14,7),(14,0),(7,0)]]==[3,3,5]
def internal_spectrum():
 out=set()
 def dfs(path,used):
  if len(path)>=3 and path[0] in adj[path[-1]]:out.add(len(path))
  for x in adj[path[-1]]:
   if x>path[0] and x not in used:dfs(path+[x],used|{x})
 for u in range(15):dfs([u],{u})
 return out
assert internal_spectrum()=={3,5,6,7,9,10,11,12,13,14,15}
def base16():
 def dfs(p):
  if len(p)==16:
   if p[0] in G[p[-1]]:yield p
  else:
   for v in G[p[-1]]:
    if v>p[0] and v not in p:
     yield from dfs(p+[v])
 for u in range(n):
  yield from dfs([u])

def find128():
 for c in base16():
  sums={0:[]}
  for i,u in enumerate(c):
   pp=ports[u]
   routes=paths[pp[c[i-1]],pp[c[(i+1)%len(c)]]]
   sums={s+k:p+[15*u+v for v in q] for s,p in sums.items()
         for k,q in routes.items() if s+k<=128}
  if 128 in sums:
   w=sums[128]
   assert len(set(w))==len(w)==128
   assert all(tuple(sorted(e)) in E for e in pairwise(w+w[:1]))
   return w
 raise AssertionError("no 128-cycle found")
if __name__=='__main__':
 a=argparse.ArgumentParser()
 a.add_argument('--edges')
 a.add_argument('--cycle128')
 x=a.parse_args()
 if x.edges:
  with open(x.edges,'w') as h:
   for u,v in sorted(E):print(u,v,file=h)
 w=find128()
 if x.cycle128:
  with open(x.cycle128,'w') as h:print(*w,file=h)
 print(15*n,len(E),len(w))
