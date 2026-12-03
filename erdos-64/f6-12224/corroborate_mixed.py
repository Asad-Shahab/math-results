from pathlib import Path
from collections import deque
import re
from halves import G,S,n
src=Path(__file__).with_name('MixedCharge.lean').read_text()
get=lambda p: re.search(p,src)[1]
labels=[int(x) for x in get(r'def shortLabels : List Nat := \[([^\]]*)\]').split(',')]
assert len(labels)==len(S)==227 and labels==sorted(S)
assert int(get(r'def shortBits : Nat := (\d+)'))==sum(1<<v for v in S)
tag=int(get(r'def bipart \(u : Nat\) : Bool := \((\d+):Nat\)'))
color={0:0}; todo=deque([0])
while todo:
 u=todo.popleft()
 for v in G[u]:
  if v not in color:
   color[v]=1-color[u];todo.append(v)
  assert color[u]!=color[v]
assert len(color)==n and tag==sum(1<<v for v in color if color[v])
print('Lean labels, short bitmask and bipartition agree exactly.')
