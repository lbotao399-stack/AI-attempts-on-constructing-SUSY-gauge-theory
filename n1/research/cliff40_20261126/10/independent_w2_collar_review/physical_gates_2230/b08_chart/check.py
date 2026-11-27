from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal
from math import factorial
import gzip,hashlib,json,zlib,sys
PINS=["30c660d449399a152378a47e540893f78cef1e4fcf55fe7f5ec86e0edd699e62","f9c966fc73fabfc2dce99598075dd2d7507cb3743a1fe405a5d0ad5d353e13b2","022f2d3b67d24305f4e997787d1d562782e800c046acc57e4837ca64a23ce809"]
def pin(x,h):
 b=Path(x).read_bytes()
 if hashlib.sha256(b).hexdigest()!=h:raise ValueError("wrong authentic input")
 return b
def eupper(x,n):
 return sum(x**i/factorial(i) for i in range(n+1))+x**(n+1)/factorial(n+1)/(1-x/(n+2))
def main(a,b,c):
 src,ref,raw=[pin(x,h) for x,h in zip([a,b,c],PINS)]
 # Original ordered coefficient at rho=1/3. Every L>= (2*pi)^4/4 >324:
 # six |integer vector|=1 each W>=pi exp(-4*pi/3)>3/150.
 # We use rational 3<pi<22/7 and upper bound exp(5)<150.
 assert F(4,3)*F(22,7)<5 and eupper(F(5),24)<150
 W=F(18,150); betaE=324*W/(F(1,2)+W)
 assert betaE>60 and betaE-F(1,12)>60
 th=F(1,12*36**4)
 assert eupper(1/(1-th*th),24)<F(11,4)
 assert b"12N^4" in ref
 out={}
 ns=set();times=set();seen=set();scope=set()
 for row in gzip.decompress(raw).splitlines():
  u,c=row.rsplit(b" ",1)
  if zlib.crc32(u)!=int(c):raise ValueError("archive CRC")
  q=json.loads(u,parse_float=Decimal)
  pair=(q["seed"],q["step"])
  if pair in seen:raise ValueError("duplicate row")
  seen.add(pair); ns.add(q["N"]);times.add(q["t"])
  if q["beta"]!=8:continue
  scope.update(q.keys())
  for z in [q["base"],*q.get("endpoints",[])]:
   m=F(z["m"])
   out[f"{z['m']}"]=str(m)
 masses=sorted(set(map(F,out.values())))
 eligible=[str(m) for m in masses if -F(1,12*6**4)<=m<=F(1,2592)]
 assert ns=={6} and times=={2} and len(seen)==8256 and eligible==["0"]
 print(json.dumps(dict(compact_source=PINS[0],reflected_source=PINS[1],archive=PINS[2],
  lowest_ordered_beta_strict_lower=str(betaE),ordered_scaled_soft_mass_lower_at_reflected_minus_cap=str(betaE-F(1,12)),
  archived_native_all_beta8_masses=list(map(str,masses)),archive_rows=len(seen),archive_periods=sorted(ns),archive_times=sorted(times),
  archive_native_masses_eligible_even_if_N6_source_domain_assumed=eligible,
  beta8_raw_contains_physical_coupling_output=bool({"physical_coupling","fixed_physical_output","physical_coupling_estimate"}&scope),
  N36_rational_probe_masses=[str(-th),"0"],N36_reflection_partition_multiplier_upper="11/4",
  qualifying_same_chart_original_sign_pair=False,physical_running_root_no_go=False,new_samples=False),sort_keys=True))
if __name__=="__main__":main(*sys.argv[1:])
