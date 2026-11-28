from pathlib import Path
s=Path('native48_orbit_shell_sixth_near_interface82.cpp').read_text()
s=s.replace('assert(mask>=0&&mask<=3);','assert(mask==7);')
s=s.replace('bool change=(j==23&&(mask&1))||(j==15&&(mask&2));','bool change=(j==23||j==15||j==46);')
s=s.replace('if(change)q.z=prod(q.z,radial(j,u[i],r[i]));','if(j==23)q.z=prod(q.z,radial(j,u[i],r[i]));')
key=' auto path=[&](int start,int stop,int l){'
assert s.count(key)==1
s=s.replace(key,r'''
 assert(rb==5&&rc==8&&cyc[rb]==46&&cyc[rc]==15);
 assert(bond[5]==6&&bond[6]==6&&bond[7]==6);
 auto internal=[&](bool fresh,int k){
   if(!fresh)return Vv[cyc[k]].local;
   vector<Loc> out(n);
   for(int i=0;i<n;i++){
    Loc z=pro(pro(fx(3,0,0,1,u[i],r[i]),fx(7,0,0,1,u[i],r[i])),fx(7,0,0,1,u[i],r[i]));
    auto e=ej({3,0,0},u[i],I(0),false).p;
    z.z=prod(z.z,e);out[i]=z;
   }
   return out;
 };
 auto arc=[&](bool fresh,int l){
   MK M(n);auto x=internal(fresh,6),y=internal(fresh,7);
   for(int e=0;e<3;e++){
    MK X(n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
     K p=kernels[6][l][i*n+j];
     if(fresh)p=size(p,I(256));
     if(e==1)p=prod(p,size(x[i].z,w[i]));
     if(e==2)p=prod(p,size(y[i].z,w[i]));
     setj(X,i*n+j,p);
    }
    if(e==0)M=std::move(X);else M=mmk(M,X);
   }
   return M;
 };
 vector<vector<K>> oldArc(L+1,vector<K>(n*n)),newArc(L+1,vector<K>(n*n));
 for(int l=0;l<=L;l++){
   auto a=arc(false,l),b=arc(true,l);
   for(int k=0;k<n*n;k++){oldArc[l][k]={Mp(a.p,k),Mp(a.k,k)};newArc[l][k]={Mp(b.p,k),Mp(b.k,k)};}
 }
 I fact[40];fact[0]=I(1);for(int k=1;k<40;k++)fact[k]=fact[k-1]*I(k);
 vector<MK> bridge;
 for(int l=0;l<=L;l++){
   vector<K> abc(n*n);bridge.emplace_back(n);
   for(int p=0;p<=L;p++)for(int q=0;q<=L;q++){
    int a=l+p+q,g=a/2;
    if(a%2||g<l||g<p||g<q)continue;
    I f=fact[g]/(fact[g-l]*fact[g-p]*fact[g-q]);
    f=sq(f)*fact[2*(g-l)]*fact[2*(g-p)]*fact[2*(g-q)]/fact[2*g+1];
    f=f*I((2*p+1)*(2*q+1));
    for(int k=0;k<n*n;k++)abc[k]=add(abc[k],size(prod(oldArc[p][k],newArc[q][k]),f));
   }
   for(int k=0;k<n*n;k++)setj(bridge.back(),k,abc[k]);
 }
 auto path=[&](int start,int stop,int l){''')
key='  while(e!=stop){\n   MK X(n);int q=cyc[e],h=bond[e];'
assert s.count(key)==1
s=s.replace(key,r'''  while(e!=stop){
   if(e==rb){
    MK X=bridge[l];
    if(e!=start){
     for(int i=0;i<n;i++)for(int j=0;j<n;j++){
      int k=i*n+j;K w0{Mp(X.p,k),Mp(X.k,k)};
      setj(X,k,prod(w0,size(D0[cyc[e]][i].z,w[i])));
     }
    }
    if(e==start)Z=std::move(X);else Z=mmk(Z,X);
    e=rc;continue;
   }
   MK X(n);int q=cyc[e],h=bond[e];''')
# The unused 4ax split runtime calls separate G/V/W paths only with both arc endpoints, as does final.
Path('native48_orbit_shell_sixth_near_interface83.cpp').write_text(s)
