from pathlib import Path
import hashlib
p=Path(__file__).with_name('floor.md')
content=p.read_bytes()
blob=hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()
assert hashlib.sha256(content).hexdigest()=='054157621c1d2f78a0440e8940bc70257f42878bad147e160387b894f2515afb'; assert blob=='d69be5f68cfd7e2d4b1cea9757565efb5be63d92'
assert 20**1000<2**4322
def ceil(a,b=1):return (a+b-1)//b
def clog(n):return (n-1).bit_length()
N=36;V=N**4;r=6*V;Vs=N**3
A=clog(r)+ceil(4322*(r//2),1000)+clog(4*N**4)
B=clog(r)+ceil(4322*(r-1),1000)+33
k0=(B-A)//5
opt=min((max(A+4*k,B-k)+1,k) for k in range(k0-1,k0+3))
generic=B-33
assert generic-opt[0]>4_000_000
print(dict(source_blob=blob,normalized_new=opt[0],h_exponent=opt[1],generic_normalized=generic,
   stratification_gain=generic-opt[0],gain_vs_old=161728412-opt[0]))
source_exp=ceil(opt[0]+clog(2*288**2*Vs),2)
print('normalized signed source complement <= 2^'+str(source_exp)+' sqrt(mu_W(complement))')
print('full negative half-cap unstratified (no Pf sign assumption): Hprime/Z < 2^'+str(generic+ceil(3*r,2*2591)))
