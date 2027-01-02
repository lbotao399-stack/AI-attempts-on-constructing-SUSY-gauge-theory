import numpy as np
rng=np.random.default_rng(305)
checks=0
for d in (2,5,10,20):
    for m in (1,d):
        for trial in range(12):
            A=rng.normal(size=(m,d))
            C0=rng.normal(size=(d,d)); C0=C0@C0.T+np.eye(d)
            root=np.linalg.cholesky(C0)
            V=A@C0@A.T
            ew,ev=np.linalg.eigh(V)
            whit=(ev*(1/np.sqrt(ew)))@ev.T
            J=whit@A@root
            assert np.linalg.norm(J@J.T-np.eye(m))<1e-8
            E=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            E=E+E.T
            eta=1/128
            E*=eta/np.linalg.norm(E,2)
            C=root@np.linalg.inv(np.eye(d)+E)@root.T
            D=J@np.linalg.inv(np.eye(d)+E)@J.T
            assert np.linalg.norm(D-whit@A@C@A.T@whit)<1e-8
            assert np.linalg.norm(D-np.eye(m),2)<=eta/(1-eta)+1e-10
            P=np.linalg.inv(D)
            assert np.linalg.norm(P-np.eye(m),2)<=2*eta+1e-10
            h=(rng.normal(size=m)+1j*rng.normal(size=m))*eta
            for _ in range(20):
                y=rng.normal(size=m)*3
                # modulus ratio to wider real density (1-6 eta) I
                logratio=-.5*np.linalg.slogdet(D)[1]-.5*np.real((y-h).T@P@(y-h))+.5*(1-6*eta)*(y@y)-.5*m*np.log(1-6*eta)
                assert logratio <= 12*eta*m+4*np.linalg.norm(h)**2/eta+1e-9
                checks+=1
print(f"PASS {checks} complex normalized marginal modulus checks")
