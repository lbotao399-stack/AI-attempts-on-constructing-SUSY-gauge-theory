const f=(a,b=1)=>[BigInt(a),BigInt(b)];
const a=([x,y],[u,v])=>[x*v+u*y,y*v], n=([x,y])=>[-x,y], s=(x,y)=>a(x,n(y)), m=([x,y],[u,v])=>[x*u,y*v], d=([x,y],[u,v])=>u<0n?[-x*v,-y*u]:[x*v,y*u], c=([x,y],[u,v])=>x*v-u*y;
const ck=(v,name)=>{if(!v)throw Error(name);};
const zero=f(0),one=f(1),sum=xs=>xs.reduce(a,zero);
let seed=17,N=0,counts=[0,0,0];
const rnd=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)>>>10);
for(let i=0;i<6144;i++){
 const r=f(1+rnd()%19,20),x=[0,0,0].map(()=>f(rnd()%21,20)),w=[0,0,0].map(()=>BigInt(rnd()%17));
 if(w.every(z=>z===0n))w[0]=1n;
 const ws=w.reduce((u,v)=>u+v,0n),p=w.map(v=>f(v,ws));
 const mu=sum(p.map((p,j)=>m(p,x[j]))), ss=sum(p.map((p,j)=>m(p,m(x[j],x[j])))), v=s(ss,m(mu,mu)),muR=s(mu,r);
 let xs,ps,jj,b;
 if(c(mu,r)<=0n&&c(ss,m(r,mu))<=0n){
  jj=0;b=one;if(c(mu,zero)===0n){xs=[zero];ps=[one]}else{const h=d(ss,mu),t=d(mu,h);xs=[zero,h];ps=[s(one,t),t]}
 } else if(c(mu,r)>0n&&c(ss,s(m(a(one,r),mu),r))<=0n){
  jj=1;const h=a(mu,d(v,muR)); b=d(v,a(v,m(muR,muR)));xs=[r,h];ps=[b,s(one,b)]
 } else {
  jj=2;const t=d(s(ss,m(r,mu)),s(one,r)),u=d(s(mu,ss),m(r,s(one,r)));b=s(one,t);xs=[zero,r,one];ps=[s(b,u),u,t];
 }
 counts[jj]++;
 ck(xs.every(x=>c(x,zero)>=0n&&c(x,one)<=0n)&&ps.every(p=>c(p,zero)>=0n),'probability');N++;
 ck(c(sum(ps),one)===0n,'mass');N++;
 ck(c(sum(ps.map((p,j)=>m(p,xs[j]))),mu)===0n,'first moment');N++;
 ck(c(sum(ps.map((p,j)=>m(p,m(xs[j],xs[j])))),ss)===0n,'second moment');N++;
 ck(c(sum(ps.filter((p,j)=>c(xs[j],r)<=0n)),b)===0n,'achiever');N++;
 ck(c(sum(p.filter((p,j)=>c(x[j],r)<=0n)),b)<=0n,'original tail');N++;
}
ck(counts.every(a=>a>0),'all regimes');
console.log(N+' exact checks, three regimes '+counts.join('/'));
