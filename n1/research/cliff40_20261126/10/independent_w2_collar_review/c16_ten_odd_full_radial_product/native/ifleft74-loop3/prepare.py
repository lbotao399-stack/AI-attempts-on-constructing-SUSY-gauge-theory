from pathlib import Path
P=Path('ifleft74-loop3');s=Path('ifleft74-loop2/radial.cpp').read_text()
s=s.replace('int main(int argc,char**argv){', (P/'transfer.inc').read_text()+'\nint main(int argc,char**argv){')
s=s.replace('vector<MK> Hs, Cs;','''vector<MK> Hs, Cs, Ct;
 vector<K> dweight(n),nw(n);
 for(int i=0;i<n;i++){
  K f=f7(u[i]);K db=prod(prod(f,f),prod(f,f));
  dweight[i]=size(prod(ex0(3,u[i]),db),w[i]);
 }
 for(int i=0;i<n;i++){
  K p{};
  for(int j=0;j<n;j++)p=add(p,prod(dweight[j],xfer(0,u[i],u[j],r[i],r[j])));
  nw[i]=size(prod(p,ex0(5,u[i])),w[i]);
 }''')
s=s.replace('Hs.push_back(H);Cs.push_back(mmk(diag(H,id,B),H));','''MK X(n),Xt(n);
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
   auto q=xfer(l,u[i],u[j],r[i],r[j]);
   setj(X,i*n+j,q);setj(Xt,j*n+i,q);
   if(i!=j){setj(X,j*n+i,q);setj(Xt,i*n+j,q);}
  }
  MK J=mmk(diag(X,id,nw),Xt);
  Hs.push_back(H);Cs.push_back(mmk(diag(H,id,B),H));
  Ct.push_back(mmk(diag(H,id,B),J));
  for(int m:{-1,1})for(int p:{-1,1}){
   I um=I(3*m)/I(5),up1=I(3*p)/I(5),rad=I(4)/I(5);K q{};
   for(int k=0;k<n;k++)q=add(q,prod(nw[k],prod(xfer(l,um,u[k],rad,r[k]),xfer(l,u[k],up1,r[k],rad))));
   auto old=size(kern(6,l,um,up1,rad,rad),I(256));
   cout<<"hyper,"<<l<<","<<m<<","<<p;out(q);
   cout<<"old,"<<l<<","<<m<<","<<p;out(old);
  }''')
s=s.replace('K q=l==0?add(add(prod(a,a),size(prod(b,b),I(3))),size(prod(c,c),I(5))):\n    add(size(prod(a,b),I(2)),size(prod(b,c),I(4)));','''K x=val(Ct[0],i),y=val(Ct[1],i),z=val(Ct[2],i);
   K q=l==0?add(add(prod(a,x),size(prod(b,y),I(3))),size(prod(c,z),I(5))):
    add(add(prod(a,y),prod(b,x)),size(add(prod(b,z),prod(c,y)),I(2)));''')
(P/'radial.cpp').write_text(s)
