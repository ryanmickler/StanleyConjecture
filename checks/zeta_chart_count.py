# Linear forms in the chart ideal (entries of XY - YX) of Haiman's chart U_mu, in the conventions
# of UnionChart.lean (mulMat): exact, sympy.
import sympy as sp
def cells(part):
    return [(i,j) for i,r in enumerate(part) for j in range(r)]
def step(d,c):
    return (c[0],c[1]+1) if d=='x' else (c[0]+1,c[1])
def chart(part):
    cs=cells(part); S=set(cs)
    var={}
    def mat(d):
        M=sp.zeros(len(cs),len(cs))
        for bi,b in enumerate(cs):
            for ci,c in enumerate(cs):
                if step(d,c) not in S:
                    v=sp.Symbol(f"{d}_{b[0]}{b[1]}_{c[0]}{c[1]}"); var[v]=(d,b,c); M[bi,ci]=v
                else:
                    M[bi,ci]=1 if b==step(d,c) else 0
        return M
    X=mat('x'); Y=mat('y')
    K=(X*Y-Y*X).applyfunc(sp.expand)
    vs=list(var)
    rows=[]
    for e in K:
        assert e.subs({v:0 for v in vs})==0
        rows.append([sp.Poly(e,*vs).coeff_monomial(v) if e!=0 else 0 for v in vs])
    rk=sp.Matrix(rows).rank() if rows else 0
    return len(vs), rk, len(cs)
tot=0; totrk=0
for part in [(2,1),(2,1),(3,2,1)]:
    nv,rk,sz=chart(part)
    print(part,"chart coordinates",nv,"rank of linear parts of XY-YX",rk,"2|mu| =",2*sz)
    tot+=nv; totrk+=rk
print("A_T coordinates",tot,"independent linear forms from the charts",totrk)
