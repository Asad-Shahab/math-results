"""Build the precise 12224-vertex mixed-gadget witness and a 128-cycle."""
import argparse
from itertools import pairwise
from halves import G, n, f, S
P=[14,7,0]
small=[[2,4],[7,2,3],[1,0,4],[7,1,14],[0,14,2],[],[],[1,3],[],[],[],[],[],[],[3,4]]
large=[[5,6],[3,5,8],[4,6,14],[1,4,5],[3,2,6],[1,3,0],[2,0,4],
       [12,13],[10,12,1],[11,13,14],[8,11,12],[10,9,13],[8,10,7],[9,7,11],[2,9]]
layouts=[small,large]
ports=[dict(zip([f[u]]+[v for v in G[u] if v!=f[u]],P)) for u in range(n)]
layout=lambda u: small if u in S else large
slots=[(u,a) for u in range(n) for a,w in enumerate(layout(u)) if w]
number={p:i for i,p in enumerate(slots)}
assert len(slots)==12224
edges=[(number[u,a],number[u,b]) for u,a in slots for b in layout(u)[a] if a<b]
edges.extend((number[u,ports[u][v]],number[v,ports[v][u]]) for u in range(n) for v in G[u] if u<v)
E={tuple(sorted(e)) for e in edges}
assert len(E)==len(edges)==18336
deg=[0]*len(slots)
for u,v in E:
 assert u!=v
 deg[u]+=1;deg[v]+=1
assert set(deg)=={3}
def all_lengths(adj,a,b):
 result={}
 def dfs(path,used):
  if path[-1]==b:
   result.setdefault(len(path),path);return
  for x in adj[path[-1]]:
   if x not in used:dfs(path+[x],used|{x})
 dfs([a],{a})
 return result
paths=[{(a,b):all_lengths(adj,a,b) for a in P for b in P if a!=b} for adj in layouts]
for k,t in enumerate([[2,2,3],[3,3,5]]):
 assert [min(paths[k][v])-1 for v in [(14,7),(14,0),(7,0)]]==t
def internal_spectrum(adj):
 out=set()
 def dfs(path,used):
  if len(path)>=3 and path[0] in adj[path[-1]]:out.add(len(path))
  for x in adj[path[-1]]:
   if x>path[0] and x not in used:dfs(path+[x],used|{x})
 for u in range(15):dfs([u],{u})
 return out
assert all(not ({4,8,16,32,64}&internal_spectrum(a)) for a in layouts)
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
   routes=paths[int(u not in S)][pp[c[i-1]],pp[c[(i+1)%len(c)]]]
   sums={s+k:p+[number[u,v] for v in q] for s,p in sums.items()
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
 print(len(slots),len(E),len(w))
