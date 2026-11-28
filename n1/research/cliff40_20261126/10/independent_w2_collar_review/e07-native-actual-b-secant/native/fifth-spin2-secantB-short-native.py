"""New endpoint 6×7 exact complete P60 w shape. Manual dispatch only."""
from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-secantB-native.py')
assert sha256(p.read_bytes()).hexdigest()=='8551b3b95560a1d870a603d62ff3758da1a4310c2f4652270172af2d026304ec'
s=p.read_text()
for a,b in [
 ('a.last<=112','a.last<=42'),
 ('NATIVE_ACTUAL_CONDITIONAL_W_RAW_Q','NATIVE_ACTUAL_SHORT_DISK_42_W_RAW_Q'),
 ('fifth-spin2-secantB-receiver.json','fifth-spin2-secantB-short-cert.json'),
 ('c829de21e425d4d77ae26d486e86f610dc710b4eb02d0ed7a9a307a3eb386482','cd95932adf67b00d22218ab8ccfb3feab6a511ccec407708ad35d255dfaa79d8'),
 ("disk_nodes=json.loads(pp.read_text())['disk_nodes']","disk_nodes=[(z['q0_interval'],z['q_axis_interval'])for z in json.loads(pp.read_text())['nodes']]"),
 ('product(range(16),range(7))','product(range(6),range(7))'),
 ('map(lambda q:ivf(F(q)),disk_nodes[ni])','map(ri,disk_nodes[ni])'),
 ('(0,27,59,111)','(0,11,20,41)')]:
 assert a in s,a
 s=s.replace(a,b)
exec(compile(s,str(p),'exec'),globals())
