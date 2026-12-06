"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a};
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);ck(b!==0n,"den");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}, A=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), N=a=>[-a[0],a[1]], S=(a,b)=>A(a,N(b)), M=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), D=(a,b)=>Q(a[0]*b[1],a[1]*b[0]), E=(a,b)=>a[0]===b[0]&&a[1]===b[1], LE=(a,b)=>a[0]*b[1]<=b[0]*a[1], ABS=a=>[a[0]<0n?-a[0]:a[0],a[1]], POW=(a,n)=>{let b=Q(1);while(n--)b=M(a,b);return b};
const pa=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,j)=>A(p[j]||Q(0),q[j]||Q(0))), ps=(p,t)=>p.map(x=>M(x,t)), pm=(p,q)=>{let a=Array.from({length:p.length+q.length-1},()=>Q(0));for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]=A(a[i+j],M(p[i],q[j]));return a}, ev=(p,t)=>p.reduceRight((x,c)=>A(M(x,t),c),Q(0));
function chev(m,z){let a=Q(1),b=z;if(m===0)return a;for(let j=1;j<m;j++){let v=S(M(Q(2),M(z,b)),a);a=b;b=v}return b}
function filter(n,b){let ell=Q(1,b*b),z0=D(A(Q(1),ell),S(Q(1),ell)),zp=[z0,D(Q(-2),S(Q(1),ell))],p=[Q(1)],q=zp;
 for(let j=1;j<n+1;j++){let r=pa(ps(pm(zp,q),Q(2)),ps(p,Q(-1)));p=q;q=r}
 let T=chev(n+1,z0),num=pa([Q(1)],ps(q,D(Q(-1),T)));ck(E(num[0],Q(0)),"vanishing numerator");return{P:num.slice(1),T,zp,ell,z0};
}
let poly=0,res=0,bound=0,matrix=0,support=0,freq=0,fill=0;
for(let b=2;b<=8;b++)for(let n=b;n<=b+10;n++){
 const {P,T,zp,ell,z0}=filter(n,b),r=Q(b+1,b-1);
 ck(E(T,D(A(POW(r,n+1),D(Q(1),POW(r,n+1))),Q(2))),"Cheb cosh root");poly++;
 for(let j=0;j<=30;j++){
  let t=Q(j,30),v=ev(P,t),ratio=D(chev(n+1,ev(zp,t)),T);
  ck(E(S(Q(1),M(t,v)),ratio),"exact filter residual");res++;
  if(LE(t,ell)){ck(LE(Q(0),v)&&LE(v,Q((n+1)*b)),"small spectrum bound");}
  else{ck(LE(ABS(v),Q(2*b*b)),"good spectrum bound");}
  bound++;
 }
}
const ma=(a,b)=>a.map((x,i)=>A(x,b[i])),ms=(a,t)=>a.map(x=>M(x,t)),mm=(a,b)=>[A(M(a[0],b[0]),M(a[1],b[2])),A(M(a[0],b[1]),M(a[1],b[3])),A(M(a[2],b[0]),M(a[3],b[2])),A(M(a[2],b[1]),M(a[3],b[3]))],mt=a=>[a[0],a[2],a[1],a[3]],mi=[Q(1),Q(0),Q(0),Q(1)],me=(a,b)=>a.every((x,j)=>E(x,b[j])),mp=(p,K)=>p.reduceRight((X,v)=>ma(mm(X,K),ms(mi,v)),ms(mi,Q(0)));
for(let b=2;b<=5;b++)for(let n=b;n<=b+5;n++)for(let h=0;h<=6;h++){
 let Delta=[Q(h,12),Q(1,7),Q(-1,8),Q(1,5)],K=mm(Delta,mt(Delta)),{P,T,zp}=filter(n,b),G=mm(mt(Delta),mp(P,K));
 let Z=ma(ms(mi,zp[0]),ms(K,zp[1])),a=mi,c=Z;
 for(let j=1;j<n+1;j++){let e=ma(ms(mm(Z,c),Q(2)),ms(a,Q(-1)));a=c;c=e}
 ck(me(ma(mi,ms(mm(Delta,G),Q(-1))),ms(c,D(Q(1),T))),"matrix filter residual");
 const R=[Q(3,5),Q(-4,5),Q(4,5),Q(3,5)],D1=mm(mm(R,Delta),mt(R)),G1=mm(mt(D1),mp(P,mm(D1,mt(D1))));
 ck(me(G1,mm(mm(R,G),mt(R))),"orthogonal covariance");matrix++;
}
for(let N=11;N<=27;N+=4)for(let n=1;n<=5;n++){
 let mult=(a,b)=>Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0n)));
 let H=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i===j?3n:((j-i+N)%N===1||(i-j+N)%N===1)?1n:0n)),K=mult(H,H),V=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i===j?1n:0n)),P=V.map(a=>a.slice());
 for(let k=1;k<=n;k++){V=mult(V,K);P=P.map((v,i)=>v.map((x,j)=>x+V[i][j]))}let G=mult(H,P);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){if(Math.min((i-j+N)%N,(j-i+N)%N)>2*n+1)ck(G[i][j]===0n,"finite hopping support");support++}
}
for(let L=1;L<=40;L++){
 let m=new Map([[0,1n]]);
 for(let j=0;j<L;j++){let q=new Map();for(let [k,v]of m)for(let t of[-1,0,1])q.set(k+t,(q.get(k+t)||0n)+v);m=q}
 ck([...m.keys()].every(k=>Math.abs(k)<=L),"exponential type");freq++;
}
const word=y=>y.flatMap((v,j)=>Array.from({length:Math.abs(v)},()=>[j,Math.sign(v)]));
function step(x,e){let y=x.slice();y[e[0]]+=e[1];return y}
function edgekey(x,e){let y=e[1]===1?x:step(x,e);return y.join(",")+":"+e[0]}
function addEdge(A,x,e,w){let k=edgekey(x,e);A.set(k,(A.get(k)||0)+w*e[1])}
function addPath(A,w,c=1){let x=[0,0,0,0];for(let e of w){addEdge(A,x,e,c);x=step(x,e)}return x}
for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++)for(let j=0;j<4;j++)for(let sg of [-1,1]){
 let y=[a,b,c,d],e=[j,sg],old=word(y).concat([e]),v=old.slice(),F=new Map(),k=v.length-1,count=0;
 while(k>0&&v[k-1][0]>j){
  let x=[0,0,0,0];for(let i=0;i<k-1;i++)x=step(x,v[i]);let u=v[k-1],w=v[k];
  addEdge(F,x,u,1);addEdge(F,step(x,u),w,1);addEdge(F,step(x,w),u,-1);addEdge(F,x,w,-1);
  [v[k-1],v[k]]=[v[k],v[k-1]];k--;count++;
 }
 if(k>0&&v[k-1][0]===j&&v[k-1][1]===-sg)v.splice(k-1,2);
 let target=word(step(y,e));ck(JSON.stringify(v)===JSON.stringify(target),"sorted coordinate path");
 let C=new Map();addPath(C,old);addPath(C,target,-1);ck([...new Set([...C.keys(),...F.keys()])].every(k=>(C.get(k)||0)===(F.get(k)||0)),"oriented exact plaquette fill");
 ck(count===y.slice(j+1).reduce((s,x)=>s+Math.abs(x),0),"linear fill length");fill++;
}
console.log(`PASS Cheb=${poly} residual=${res} bounds=${bound} matrix=${matrix} support=${support} frequency=${freq} coordinateFill=${fill}`);
