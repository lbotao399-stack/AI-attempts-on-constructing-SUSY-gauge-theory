// Exact modular replay of both AP seam and supported Wilson bond Woodbury; reduced spatial fixture only.
let checks=0, skips=0;
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p;
 const ii=Array.from({length:p},(_,j)=>j).find(j=>m(j*j)===p-1);
 const inv=x=>{if(!m(x))throw Error('zero divisor');let n=p-2,z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const I=d=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>+(i===j)));
 const zeros=(d,e=d)=>Array.from({length:d},()=>new Array(e).fill(0));
 const add=(A,B)=>A.map((r,i)=>r.map((a,j)=>m(a+B[i][j]))), sc=(f,A)=>A.map(r=>r.map(a=>m(f*a)));
 const sub=(A,B)=>add(A,sc(-1,B));
 const prod=(A,B)=>A.map(r=>B[0].map((_,j)=>m(r.reduce((s,a,k)=>s+a*B[k][j],0))));
 const same=(A,B,str)=>{for(let i=0;i<A.length;i++)for(let j=0;j<A[0].length;j++){checks++;if(m(A[i][j])!==m(B[i][j]))throw Error(str+" "+i+","+j+" prime "+p);}};
 function inverse(A){
  const n=A.length,X=A.map((r,i)=>r.concat(I(n)[i]));
  for(let i=0;i<n;i++){let j=i;while(j<n&&!X[j][i])j++;if(j===n)return null;
   [X[i],X[j]]=[X[j],X[i]];const u=inv(X[i][i]);X[i]=X[i].map(a=>m(u*a));
   for(let k=0;k<n;k++)if(k!==i){const x=X[k][i];X[k]=X[k].map((a,l)=>m(a-x*X[i][l]));}
  }return X.map(r=>r.slice(n));
 }
 const gm=[[1,0],[0,-1]],gt=[[0,1],[1,0]];
 const sp=sc(inv(2),add(I(2),gm)),sm=sc(inv(2),sub(I(2),gm));
 const tp=sc(inv(2),add(I(2),gt)),tm=sc(inv(2),sub(I(2),gt));
 function powers(a,n){let r=[1];for(let k=1;k<=n;k++)r.push(m(r[k-1]*a));return r;}
 for(const N of [6,8,10,12]){
  const L=3,d=2*N*L,idx=(t,x)=>2*(L*t+x);
  const acoords=Array.from({length:N},(_,t)=>t).filter(t=>(t+N)%3!==1);
  const kdim=acoords.length*2;
  const U=I(d),W=I(d),Wi=I(d), w=powers(7,N),wi=powers(inv(7),N);
  const wx=I(kdim),wxi=I(kdim);
  const xm=zeros(d,kdim),ym=zeros(kdim,d),b=zeros(kdim);
  const shift=(S,i,j,M,f=1)=>{for(let z=0;z<2;z++)for(let y=0;y<2;y++)S[i+z][j+y]=m(S[i+z][j+y]+f*M[z][y]);};
  for(let repeat=0;repeat<2;repeat++){
   const D0=sc(m(2+(repeat===0?-inv(2):-inv(17))),U),Du=D0.map(r=>r.slice());
   for(let t=0;t<N;t++)for(let x=0;x<L;x++){
    const i=idx(t,x),scal=m(w[Math.min(t,N-t)]),isc=wi[Math.min(t,N-t)];
    W[i][i]=W[i+1][i+1]=scal;Wi[i][i]=Wi[i+1][i+1]=isc;
    for(const D of [D0,Du]){
     shift(D,i,idx(t,(x+1)%L),sm,-1);shift(D,i,idx(t,(x+L-1)%L),sp,-1);
     shift(D,i,idx((t+1)%N,x),tm,t===N-1?1:-1);
     shift(D,i,idx((t+N-1)%N,x),tp,t===0?1:-1);
    }
   }
   for(let j=0;j<acoords.length;j++){
    const t=acoords[j],i=idx(t,0),ell=idx(t,1),k=2*j;
    const h=m((t+3+repeat)*inv(41)), ds=inv(m(1+h*h));
    const zh=m((1-h*h+2*ii*h)*ds),z=m(zh*zh),zi=inv(z);
    shift(Du,i,ell,sm,1-z);shift(Du,ell,i,sp,1-zi);
    if(repeat===0){shift(xm,i,k,sm);shift(xm,ell,k,sp);shift(ym,k,ell,sm);shift(ym,k,i,sp);}
    shift(b,k,k,sm,1-z);shift(b,k,k,sp,1-zi);
    wx[k][k]=wx[k+1][k+1]=W[i][i];wxi[k][k]=wxi[k+1][k+1]=Wi[i][i];
   }
   same(sub(Du,D0),prod(prod(xm,b),ym),"exact directed clean Wilson hop at same bond");
   same(prod(W,xm),prod(xm,wx),"clock weight commutes with hop endpoint embedding");
   same(prod(ym,Wi),prod(wxi,ym),"clock weight commutes with hop endpoint extraction");
   const D0w=prod(prod(W,D0),Wi),Duw=prod(prod(W,Du),Wi);
   for(let x=0;x<L;x++){
    const a=idx(N-1,x),b0=idx(0,x);
    same(D0w.slice(a,a+2).map(r=>r.slice(b0,b0+2)),sc(7,tm),"actual AP minus seam times weight, no wrap omission");
    same(D0w.slice(b0,b0+2).map(r=>r.slice(a,a+2)),sc(inv(7),tp),"other AP seam orientation");
   }
   const Gw=inverse(D0w),F=inverse(Duw),Go=inverse(D0);
   if(!Gw||!F||!Go){skips++;for(const r of b)r.fill(0);continue;}
   same(Gw,prod(prod(W,Go),Wi),"exact weighted free inverse");
   same(sub(Gw,Go),sc(-1,prod(prod(Gw,sub(D0w,D0)),Go)),"weighted free difference identity");
   const H=prod(prod(ym,Gw),xm),M=inverse(add(I(kdim),prod(H,b)));
   if(!M)throw Error("weighted complement singular with invertible full operator");
   const wb=sub(Gw,prod(prod(prod(prod(prod(Gw,xm),b),M),ym),Gw));
   same(F,wb,"complete weighted same-bond directed Wilson resolvent");
   same(prod(Duw,F),U,"actual inverse with both AP arcs");
   for(const r of b)r.fill(0);
  }
 }
}
// Exact final rational margins, including 3/mu spatial bound with temporal weight.
const ck=x=>{if(!x)throw Error('analytic rational margin');checks++;};
ck(249n*2048n+500n < 499n*1024n);
ck((249n*2048n+500n)*100000n+60n*500n*2048n <49910n*500n*2048n);
ck(12n*16384n+4n*24n <501n*24n*16384n/1000n);
const moments=[2n,2n,6n,26n];
ck(moments[3]+6n*moments[2]+12n*moments[1]+8n*moments[0]===102n);
ck(3n*48n*10000n*102n <6000000n*47n);
console.log(checks+' exact AP seam, complete weighted Wilson bond and rational margin assertions passed; '+skips+' modular singular fixtures skipped.');
