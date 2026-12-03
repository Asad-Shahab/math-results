"""Check that the Lean source literals encode the graph6 and reproduced orientation."""
from pathlib import Path
from verify import G, n, f, cyc, rank

def l(vs):
 return '['+','.join(map(str,vs))+']'
def tree(A,i=0):
 if len(A)==1:return str(A[0])
 m=len(A)//2
 return f'(if u < {i+m} then {tree(A[:m],i)} else {tree(A[m:],i+m)})'
def edges(A,i=0):
 if len(A)==1:return l(A[0])
 m=len(A)//2
 return f'(if v < {i+m} then {edges(A[:m],i)} else {edges(A[m:],i+m)})'
root=Path(__file__).resolve().parent
src=(root/'Input.lean').read_text()
assert 'def nbr (v : Nat) : List Nat :=\n'+edges(G)+'\n' in src
src=(root/'ShapeData.lean').read_text()
for tag,table,default in [
 ('chosen',[f[u] for u in range(n)],191),
 ('rank',[rank[u] for u in range(n)],0),
 ('tick',[cyc.index(u) if u in cyc else 0 for u in range(n)],311)]:
 assert f'def {tag} (u : Nat) : Nat := if u < 936 then '+tree(table)+f' else {default}\n' in src
print('Lean adjacency and orientation encodings exactly match independent graph6 replay.')
