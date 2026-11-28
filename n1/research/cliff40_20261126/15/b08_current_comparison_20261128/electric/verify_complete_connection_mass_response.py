#!/usr/bin/env python3
"""Exact auxiliary full-Fock algebra; not an original physical lattice integral."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sympy as s

HERE=Path(__file__).resolve().parent
checks=0
def check(condition, label):
    global checks
    if not condition:
        raise AssertionError(label)
    checks += 1

def zero(n):
    return s.SparseMatrix(n,n,{})
def annihilation(mode, count):
    dim=1<<count
    return s.SparseMatrix(dim,dim,{
        (bits^(1<<mode),bits):(-1)**((bits&((1<<mode)-1)).bit_count())
        for bits in range(dim) if bits&(1<<mode)
    })

def root_connection(diagonal_root, root_mass, tangent, mixed):
    dim=len(diagonal_root)
    q=s.SparseMatrix(dim,dim,{
        (i,j):v/(diagonal_root[i]+diagonal_root[j])
        for (i,j),v in tangent.todok().items()
    })
    qm=s.SparseMatrix(dim,dim,{
        (i,j):(mixed[i,j]-(root_mass[i]+root_mass[j])*q[i,j])
              /(diagonal_root[i]+diagonal_root[j])
        for (i,j) in set(tangent.todok())|set(mixed.todok())
    })
    conn=s.SparseMatrix(dim,dim,{
        (i,j):(1/diagonal_root[i]-1/diagonal_root[j])*v
        for (i,j),v in q.todok().items()
    })
    conn_mass=s.SparseMatrix(dim,dim,{
        (i,j):(-root_mass[i]/diagonal_root[i]**2
               +root_mass[j]/diagonal_root[j]**2)*q[i,j]
              +(1/diagonal_root[i]-1/diagonal_root[j])*qm[i,j]
        for (i,j) in set(q.todok())|set(qm.todok())
    })
    return conn,conn_mass,q,qm

modes=6
dim=1<<modes
c=[annihilation(i,modes) for i in range(modes)]
cd=[a.T for a in c]
linear=c+cd
Id=s.eye(dim)
# All six modes occur in both the hopping and pairing tangent.
roots=[s.Rational(1),s.Rational(3,2),s.Rational(2),
       s.Rational(5,2),s.Rational(3,2),s.Rational(2)]
b=[x*x for x in roots]
H=zero(modes)
P=zero(modes)
for i in range(modes):
    j=(i+1)%modes
    H[i,j]=H[j,i]=s.Rational(i+1,80)
    P[i,j]=s.Rational(i+1,96)
    P[j,i]=-P[i,j]
    H[i,i]=s.Rational(i+1,60)
B=s.diag(*b)
Bi=s.diag(*[1/x for x in b])
Fdiag=[s.sympify(s.prod(b[i] for i in range(modes) if not bits&(1<<i)))
       for bits in range(dim)]
Rdiag=[s.sympify(s.prod(roots[i] for i in range(modes) if not bits&(1<<i)))
       for bits in range(dim)]
Fm_diag=[Fdiag[bits]*sum(1/b[i] for i in range(modes)
                              if not bits&(1<<i))
         for bits in range(dim)]
Rm_diag=[Fm_diag[i]/(2*Rdiag[i]) for i in range(dim)]
F=s.diag(*Fdiag)
Fm=s.diag(*Fm_diag)
left=zero(dim)
number=zero(dim)
number_mass=zero(dim)
for i in range(modes):
    for j in range(modes):
        left-=P[i,j]*c[i]*c[j]/2
        number+=(Bi*H)[i,j]*cd[i]*c[j]
        number_mass+=(Bi**2*H)[i,j]*cd[i]*c[j]
G=s.trace(Bi*H)*Id-number
Gm=-s.trace(Bi**2*H)*Id+number_mass
DF=left*F+F*left.T+G*F
DFm=left*Fm+Fm*left.T+Gm*F+G*Fm
check(DF==DF.T,"complete Gaussian tangent self-adjoint")
check(DFm==DFm.T,"complete Gaussian mixed tangent self-adjoint")
check(all(any(P[i,j]!=0 for j in range(modes)) for i in range(modes)),
      "all canonical modes in pairing tangent")
CF,CFm,Q,Qm=root_connection(Rdiag,Rm_diag,DF,DFm)
check(not (CF.atoms(s.Float)|CFm.atoms(s.Float)),"no floating coefficients")
check(CF==-CF.T and CF!=zero(dim),"nonzero complete anti-Hermitian connection")
check(CFm==-CFm.T and CFm!=zero(dim),"nonzero complete differentiated connection")
check(s.trace(CF)==0 and s.trace(CFm)==0,"no hidden scalar in either connection")

S=s.diag(*(b+[1/x for x in b]))
Sm=s.diag(*([s.Integer(1)]*modes+[-1/x**2 for x in b]))
DS=s.BlockMatrix([[H,P.T*Bi],[Bi*P,-Bi*H.T*Bi]]).as_explicit()
DSm=s.BlockMatrix([[s.zeros(modes),-P.T*Bi**2],
                  [-Bi**2*P,Bi**2*H.T*Bi+Bi*H.T*Bi**2]]).as_explicit()
Sroots=roots+[1/x for x in roots]
Srootm=[Sm[i,i]/(2*Sroots[i]) for i in range(2*modes)]
# Canonical matrices have the reverse order to the Fock matrices.
CS_op,CSm_op,QS,QSm=root_connection(Sroots,Srootm,DS,DSm)
CS=-CS_op
CSm=-CSm_op
for i,A in enumerate(linear):
    actual=CF*A-A*CF
    expected=sum((CS[i,j]*linear[j] for j in range(2*modes)),zero(dim))
    check(actual==expected,f"whole connection on canonical row {i}")
for i,A in enumerate(linear):
    actual=CFm*A-A*CFm
    expected=sum((CSm[i,j]*linear[j] for j in range(2*modes)),zero(dim))
    check(actual==expected,f"whole mixed derivative on canonical row {i}")

R=s.diag(*Rdiag)
Ri=s.diag(*[1/x for x in Rdiag])
Rm=s.diag(*Rm_diag)
Rim=s.diag(*[-Rm_diag[i]/Rdiag[i]**2 for i in range(dim)])
for i in range(modes):
    ann=Ri*c[i]*R
    cre=R*cd[i]*Ri
    annm=Rim*c[i]*R+Ri*c[i]*Rm
    crem=Rm*cd[i]*Ri+R*cd[i]*Rim
    # Exact adjoint-related row orders, with the entire cubic product retained.
    check(ann.T==cre and annm.T==crem,f"both coherent orders {i}")
    left_m=annm*CF+ann*CFm
    right_m=CFm*cre+CF*crem
    check(left_m.T==-right_m,f"complete differentiated cubic orders {i}")
    check(left_m!=zero(dim),f"complete cubic derivative retained {i}")

a=s.Rational(2591,2592)
check(1/a<s.Rational(1001,1000),"cap inverse")
check(1/a**2<s.Rational(1003,1000),"cap inverse square")
check(1/a**3<s.Rational(1004,1000),"cap inverse cube")
check(s.Rational(16,5)**2>10,"sqrt ten bound")
check(s.Rational(7001,1000)+10*s.Rational(1001,1000)<18,
      "complete S and inverse condition bound")
check(10*s.Rational(1003,1000)<11,"mass S bound")
check(8+16*s.Rational(16,5)*s.Rational(1001,1000)
      +80*s.Rational(1003,1000)<140,"gauge S bound")
check(16*s.Rational(16,5)*s.Rational(1003,1000)
      +160*s.Rational(1004,1000)==s.Rational(132496,625),
      "mixed S bound exact arithmetic")
check(s.Rational(132496,625)<212,"mixed S bound")
check(s.Rational(18*212,4)+s.Rational(18**2*11*140,4)==125694,
      "full Fock connection derivative constant")
check(s.Rational(297*3*31,2)+s.Rational(125694*1001,1000)
      ==s.Rational(69815097,500)<140000,"both full coherent constants")
check(2*9*140000==2520000,"four spinor rows and original spatial sum")
check(113<s.Rational(8,3)**5,"connection logarithm cap")

result={
    "author":"ChatGPT, GPT-6 Astra Pro, /root/electric_estimate",
    "human_operator":"Li Botao",
    "input_commit":"7e9f165bab5eae628409d158ba6c9ec9f38cc2ce",
    "scope":"auxiliary complete six-mode Gaussian Fock algebra and exact constants; no physical gauge integral",
    "primary_groups":[
        "complete Gaussian and centered quadratic tangents",
        "complete Fock/canonical connection and mixed derivative",
        "both coherent orders with complete differentiated cubic operators",
        "exact signed-cap and full-source constants"
    ],
    "primary_group_count":4,
    "internal_exact_assertions":checks,
    "complete_fock_dimension":dim,
    "complete_linear_canonical_dimension":2*modes,
    "all_modes_and_all_occupations_retained":True,
    "connection_mass_constant":125694,
    "coherent_product_mass_constant":140000,
    "whole_connection_column_mass_coefficient":2520000,
    "physical_tuning_proved":False,
    "proof_sha256":hashlib.sha256((HERE/"complete_connection_mass_response.md").read_bytes()).hexdigest(),
    "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
}
(HERE/"complete_connection_mass_response_checks.json").write_text(
    json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))

