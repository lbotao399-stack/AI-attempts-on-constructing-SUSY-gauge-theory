
import numpy as np,itertools
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e4=np.eye(4);G=[np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]
eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]]);ch4=np.diag([1,1,-1,-1])
tree={(6,1):-.053137504489907325,(8,1):-.05393103371872685,(4,1):-.046596038990994265,(4,2):.012826427388780651,(6,2):.0036226237502305,(6,3):.0007096499204478611,(8,2):.0031944389880781236,(8,3):.00021323731142282537,(8,4):.000060386466017293345}
c2={(4,1):.0025978490630716618,(4,2):-.005324667413960973,(6,2):-.0015019581526799185,(6,3):-.00040199813516816397,(8,2):-.0012436341758622306,(8,3):-.00010880958967983302,(8,4):-.000039756183899705316}
for n in [4,6,8]:
 shape=(n,)*4;V=n**4;coords=np.array(list(itertools.product(range(n),repeat=4)));ap=(2*coords+1)*np.pi/n
 H=ch4@((3-np.sum(np.cos(ap),axis=-1))[:,None,None]*e4+1j*sum(np.sin(ap[:,m])[:,None,None]*G[m]for m in range(4)))
 omega=np.sqrt((3-np.sum(np.cos(ap),axis=-1))**2+np.sum(np.sin(ap)**2,axis=-1))
 D=(e4+ch4@H/omega[:,None,None])/2;Di=np.linalg.inv(D);P=-(Di-e4)@Ci
 # independent spin symbol: D^-1-I = -i gamma.s/(omega+B)
 B=3-np.sum(np.cos(ap),axis=-1)
 Pc=1j*sum(np.sin(ap[:,m])[:,None,None]*G[m]for m in range(4))/(omega+B)[:,None,None]@Ci
 print("N",n,"symbol identity maxerr",np.max(abs(P-Pc)))
 for r in range(1,n//2+1):
  phase=np.exp(-1j*ap[:,3]*r)
  block=np.einsum('p,pij->ij',phase,P)/V
  scalar=-np.sum(np.sin(ap[:,3])*np.sin(ap[:,3]*r)/(omega+B))/V
  # G4 Ci row0 col3 = -1, therefore P03=−i sin p4/(omega+B); Fourier real = −sin p4 sin(rp4)/(omega+B)
  assert abs(block[0,3]-scalar)<1e-12
  delta=8*block[0,3]/V
  w0=tree.get((n,r));cv=c2.get((n,r))
  print(f"N={n} r={r} P03={block[0,3]:.16g} soft={delta:.16g} W0={w0} full={(w0+delta.real)if w0 is not None else None} delta/W0={(delta.real/w0)if w0 is not None else None} C2={cv} ratio={(delta.real/cv)if cv is not None else None}")

