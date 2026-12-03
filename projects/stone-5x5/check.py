"""Run with Python 3 and SymPy. All arithmetic is exact."""
from itertools import combinations, permutations, product
from sympy import Matrix, symbols, eye, zeros, simplify

V = tuple(range(4))
edges = tuple(permutations(V, 2))
perm = tuple(permutations(V))
admissible = []
for mask in range(1 << len(edges)):
    E = {e for j, e in enumerate(edges) if mask & (1 << j)}
    if any((j,i) in E for i,j in E):
        continue
    if any((i,j) in E and (j,k) in E and (k,i) in E for i,j,k in permutations(V,3)):
        continue
    covers = [p for p in perm if all((i,p[i]) in E for i in V)]
    if covers:
        assert len(covers) == 1 and E == set(enumerate(covers[0]))
        assert all(covers[0][covers[0][i]] != i for i in V)
        admissible.append(covers[0])
assert len(admissible) == 6
print("4096 loopless support graphs: exactly six labelled chordless four-cycles survive.")

# Consequences of the 2+2 shape for the signs of each surviving cycle.
sign_words = set()
for p in admissible:
    for negs in product((False,True),repeat=4):
        if sum(negs) % 2:
            continue
        # Check existence of a simultaneous permutation realizing the two upper
        # triangular nonpositive diagonal blocks and nonnegative crossing blocks.
        for v in perm:
            block = {v[0]:0,v[1]:0,v[2]:1,v[3]:1}
            if all(((i,p[i]) in [(v[0],v[1]),(v[2],v[3])]) if negs[i]
                   else block[i] != block[p[i]] for i in V):
                order = [0,p[0],p[p[0]],p[p[p[0]]]]
                sign_words.add(tuple(negs[i] for i in order))
                break
assert sign_words == {(False,)*4,(False,True,False,True),(True,False,True,False)}
print("2+2 sign check: only positive or alternating words occur.")

c = Matrix(symbols("c0:4"))
d = Matrix(1,4,symbols("d0:4"))
a = symbols("a")
ix = [1,0,3,2,4]
for weights in ((1,1,1,1),(1,-1,1,-1)):
    B = zeros(4)
    for i,w in enumerate(weights):
        B[i,(i+1)%4] = w
    M = B.row_join(c).col_join(d.row_join(Matrix([[a]])))
    Bi = B.inv()
    P = Bi.row_join(-Bi*c).col_join((d*Bi).row_join(Matrix([[a]])-d*Bi*c))
    for k in range(6):
        for S in combinations(range(5),k):
            U = sorted(set(V)^set(S))
            assert simplify(P.extract(S,S).det()*B.det()-M.extract(U,U).det()) == 0
    for i,w in enumerate(weights):
        S = [i,(i+1)%4,4]
        assert simplify(M.extract(S,S).det()-w*c[(i+1)%4]*d[i]) == 0
        R = [i,4]
        assert simplify(M.extract(R,R).det()+c[i]*d[i]) == 0
    if weights == (1,-1,1,-1):
        P = P.extract(ix,ix)
        assert P[:4,:4] == B
        assert P[:4,4] == Matrix([-c[0],c[3],-c[2],c[1]])
        assert P[4,:4] == Matrix([[-d[2],d[1],-d[0],d[3]]])
        assert simplify(P[4,4]-(a-d[1]*c[0]+d[2]*c[1]-d[3]*c[2]+d[0]*c[3])) == 0
        for q,z in [((-1,1,1,0),(0,1,0,0)),((1,0,-1,1),(0,0,0,1))]:
            assert min(B*Matrix(z)+Matrix(q)) >= 0
print("Both normal forms: 64 symbolic pivot-minor checks; exterior pairs, triples,")
print("alternating pivot data and feasibility of the two witness core points verified.")
