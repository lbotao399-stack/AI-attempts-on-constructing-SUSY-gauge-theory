from pathlib import Path
s=Path('ifleft74-loop/radial.cpp').read_text()
s=s.replace('vector<K> A(n),B(n),C(n);','vector<K> A(n),B(n),C(n);')
s=s.replace('A[i]=size(prod(prod(ex0(2,u[i]),f3),g),w[i]);','A[i]=size(prod(ex0(2,u[i]),f3),w[i]);')
s=s.replace('B[i]=C[i]=size(prod(ex0(3,u[i]),f3),w[i]);','B[i]=size(prod(ex0(3,u[i]),f3),w[i]);C[i]=size(prod(ex0(3,u[i]),prod(g,g)),w[i]);')
s=s.replace('for(int l=0;l<=2;l++){\n  MK H(n);','vector<MK> Hs, Cs;\n for(int l=0;l<=2;l++){\n  MK H(n);')
s=s.replace('  MK X=diag(mmk(diag(H,id,B),H),A,C);','''  Hs.push_back(H);Cs.push_back(mmk(diag(H,id,B),H));
 }
 // Middle two paths have equal radial profiles but independent Haar spins.
 // Project [sum(2j+1)C_j P_j]^2 onto exact Legendre slots l=0,1.
 for(int l=0;l<=1;l++){
  MK H=Hs[l],M(n);
  for(int i=0;i<n*n;i++){
   K a=val(Cs[0],i),b=val(Cs[1],i),c=val(Cs[2],i);
   K q=l==0?add(add(prod(a,a),size(prod(b,b),I(3))),size(prod(c,c),I(5))):
    add(size(prod(a,b),I(2)),size(prod(b,c),I(4)));
   setj(M,i,q);
  }
  MK X=diag(M,A,C);''')
Path('ifleft74-loop2/radial.cpp').write_text(s)
