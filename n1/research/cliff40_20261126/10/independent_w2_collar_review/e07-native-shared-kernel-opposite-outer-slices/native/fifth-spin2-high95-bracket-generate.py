from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import subprocess,sys
def write(path,txt):Path(path).write_text(txt)
def sha(path):return sha256(Path(path).read_bytes()).hexdigest()
for side,sgn in [('loU',-1),('hiU',1)]:
 u=F(4,25)+sgn*F(1,2**23);b0=(1-u*u)/(1+u*u);a=2*u/(1+u*u)
 tag='fifth-spin2-high95-'+side
 s=Path('fifth-spin2-high95-pressure.py').read_text()
 s=s.replace("'609/641'",repr(str(b0))).replace("'-200/641'",repr(str(-a))).replace('F(200,641)',f"F('{a}')").replace('F(609,641)',f"F('{b0}')")
 pressure=tag+'-pressure.py';write(pressure,s)
 out=tag+'-pressure.json'
 with open(out,'w') as fp:subprocess.run([sys.executable,'-B','-W','error',pressure],stdout=fp,check=True)
 s=Path('fifth-spin2-high95-positive-receiver.py').read_text()
 s=s.replace('fifth-spin2-high95-pressure.json',out)
 old=sha('fifth-spin2-high95-pressure.json');assert old in s
 s=s.replace(old,sha(out))
 receiver=tag+'-receiver.py';write(receiver,s)
 rj=tag+'-receiver.json'
 with open(rj,'w') as fp:subprocess.run([sys.executable,'-B','-W','error',receiver],stdout=fp,check=True)
 s=Path('fifth-spin2-high95-native.py').read_text()
 coord=[F(4,5)*b0,F(3,5)*b0,-F(4,5)*a,F(3,5)*a]
 s=s.replace("'2436/3205','1827/3205','-160/641','120/641'",','.join(repr(str(x))for x in coord))
 s=s.replace('F(609,641)',f'F({b0.numerator},{b0.denominator})').replace('F(200,641)',f'F({a.numerator},{a.denominator})')
 s=s.replace('fifth-spin2-high95-positive-receiver.json',rj).replace(sha('fifth-spin2-high95-positive-receiver.json'),sha(rj))
 write(tag+'-native.py',s)
 s=Path('fifth-spin2-high95-merge.py').read_text().replace('fifth-spin2-high95-pressure.py',pressure).replace(sha('fifth-spin2-high95-pressure.py'),sha(pressure))
 s=s.replace('fifth-spin2-high95-positive-receiver.json',rj).replace(sha('fifth-spin2-high95-positive-receiver.json'),sha(rj))
 s=s.replace('F(609,641)',f'F({b0.numerator},{b0.denominator})').replace('F(200,641)',f'F({a.numerator},{a.denominator})')
 write(tag+'-merge.py',s)
 print(side,u,b0,a,coord)
