"""Independent verifier of minimum cyclic nonbacktracking charge."""
from halves import G,n,charge
ids={(u,v):i for i,(u,v) in enumerate((u,v) for u in range(n) for v in G[u])}
edges=[[(ids[v,w],charge(u,v,w)) for w in G[v] if w!=u] for u,v in ids]
assert len(ids)==2808
settled=0
shortest=None
for root in range(len(edges)):
 bucket=[[] for _ in range(66)]
 dist=[66]*len(edges)
 dist[root]=0
 bucket[0].append(root)
 for d,level in enumerate(bucket):
  for p in level:
   if dist[p]!=d:continue
   settled+=1
   for q,w in edges[p]:
    cand=d+w
    if q==root and cand<=65:
     assert cand>=65, (root,p,d,w)
     shortest=cand
    if cand<dist[q]:
     dist[q]=cand
     bucket[cand].append(q)
assert shortest==65
print('Minimum positive closed-walk charge',shortest,'across',len(edges),'states;',settled,'settled distances')
