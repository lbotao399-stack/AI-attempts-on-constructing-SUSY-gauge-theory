import hashlib,json
from fractions import Fraction
from pathlib import Path
src={
 "Scale.lean":"d395395835175af3aa44016340d78419345d5c92fcda42a1f6be7c8d11efd6b1",
 "period.md":"4bd79e9daf0cf210f93b95e10a1e71c21120c58400b60e380354bcc67f31eacf",
 "fine.md":"0d0dbab28640198e25a0c88f170f1231afd731d625da465b04310dae36ee9756",
 "block.md":"c59fe23cdfb0d054e952ed1a1dc447b1242fb057580f432ad06dd1033822d3b2",
 "root.md":"9147d7ea6864d03fc409ef03374ee8b5d2e41ec0ee8f36888ebe1e7a49053b81",
}
for path,sha in src.items():
 p=Path(__file__).with_name(path)
 assert hashlib.sha256(p.read_bytes()).hexdigest()==sha,path

def native_geom(n):
 return n%36==0 and n//9>=9
assert [n for n in range(1,109) if native_geom(n)]==[108]
out=[]
for n in (48,81,108):
 v=n**4
 ns=[n,n//3]+([n//9] if n%9==0 else [])
 row=dict(N=n,sides=ns,t_transport=[str(Fraction(n,3**(j+1))) for j in range(len(ns))],
    period_four=[s%4==0 for s in ns], output_floor=[s>=9 for s in ns[1:]],
    overlap_bare_degrees=[12*s**4-2*s//3-1 if s>=36 and s%3==0 else None for s in ns],
    V=v,bonds=4*v,fermion_dim=12*v,fermion_conservative_block_slot_upper=9*12*12*v,
    vector_real64_bytes=8*12*v,complex128_dense_bytes=16*(12*v)**2,
    block_first_q_entries=12*v,lift_first_Pf_exponents=[6*(n//3)**4,6*v],
    stricter_reflected_negative_endpoint=str(-Fraction(1,12*v)),
    beta_thresholds={"D_fixed_bare":4,"first_mass_tail_coupling_restriction":64},
    thermal_mass_tail_exponents_b=[str(-Fraction(s,4)) for s in ns[1:]],
    formal_two_step_geometry_only=native_geom(n),
    volume_vs_48=str(Fraction(v,48**4)))
 out.append(row)
assert out[2]["overlap_bare_degrees"]==[1632586679,20155367,None]
assert 18*2**20*10 < 12*108**4 # since PI^2<10; reflected cap inside nominal max chart radius, not guaranteed actual R
print(json.dumps({"sources":src,"policy":"geometric and exact resource scaling only; no sampled output, verifier qualification, H4, or terminal chart","rows":out},indent=2))
