// Node >=18; independent exact rational replay, not physical Haar integration.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){const t=a%b;a=b;b=t}return a<0n?-a:a};
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error('division by zero');if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
const a=(x,y)=>q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]), mul=(x,y)=>q(x[0]*y[0],x[1]*y[1]);
const minus=(x,y)=>a(x,q(-y[0],y[1])), div=(x,y)=>mul(x,q(y[1],y[0])), eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
const sum=x=>x.reduce(a,q(0)), zero=q(0), one=q(1), tr=A=>a(A[0],A[3]), scale=(A,r)=>A.map(x=>mul(x,r)), sub=(A,B)=>A.map((x,i)=>minus(x,B[i]));
const outer=(I,J)=>I.flatMap(x=>J.map(y=>mul(x,y))), psd=A=>A[0][0]>=0n&&A[3][0]>=0n&&minus(mul(A[0],A[3]),mul(A[1],A[2]))[0]>=0n;
const eye=t=>[t,zero,zero,t], cols=(xs,f)=>Array.from({length:xs.length},(_,i)=>f(xs[i],i));
let checks=0, visited=0, zeroFibers=0;
function test(cond){checks++;if(!cond)throw Error('check '+checks)}
for(let seed=0;seed<24;seed++){
 const extWeights=[q(1,6),q(1,3),q(1,2)], wp=[q(1,9),q(2,9),q(1,3),q(1,3)], K=q(24+seed%4);
 const stats=extWeights.map((we,e)=>{
  const Y=wp.map((_,i)=>[e===0&&seed%3===0?q(0):q((31*seed+7*i+13*e)%17-8),e===0&&seed%3===0?q(0):q((11*seed+3*i+5*e)%19-9)]);
  const A=Y.map(r=>sum(r.map(v=>q(v[0]<0n?-v[0]:v[0],v[1])))), U=A.map((x,i)=>a(x,q((i+e)%4,4))), L=A.map(x=>mul(x,q(3,4)));
  const m=xs=>sum(cols(xs,(x,i)=>mul(x,wp[i]))), av=m(A), uv=m(U), lv=m(L), I=cols(Y[0],(_,i)=>m(Y.map(x=>x[i])));
  if(!av[0])zeroFibers++;
  const exact=av[0]?scale(outer(I,I),div(one,av)):eye(zero);
  let accum=eye(zero);
  const walk=(indices,weight,j,out)=>{
   if(indices.length===j+2){
    const [i,k]=indices; const x=outer(Y[i],Y[k]), y=outer(Y[k],Y[i]);
    const w=div(mul(weight,indices.slice(2).map(b=>minus(one,div(U[b],K))).reduce(mul,one)),mul(K,q(2)));
    for(let b=0;b<4;b++)out[b]=a(out[b],mul(w,a(x[b],y[b])));
    visited++;return;
   }
   for(let i=0;i<4;i++)walk([...indices,i],mul(weight,wp[i]),j,out);
  };
  let g=zero,p=one;
  for(let j=0;j<=2;j++){
   let b=eye(zero);walk([],one,j,b);
   for(let k=0;k<4;k++)accum[k]=a(accum[k],b[k]);
   g=a(g,div(p,K));p=mul(p,minus(one,div(uv,K)));
   const pred=scale(outer(I,I),g);
   for(let k=0;k<4;k++)test(eq(accum[k],pred[k]));
   const gap=sub(exact,accum), er=a(minus(uv,lv),mul(uv,p));
   test(psd(gap));test(minus(er,tr(gap))[0]>=0n);
  }
  return {av,uv,lv,I,exact,accum,error:a(minus(uv,lv),mul(uv,p))};
 });
 const joint=f=>sum(cols(stats,(x,i)=>mul(f(x),extWeights[i])));
 const av=joint(x=>x.av),uv=joint(x=>x.uv),lv=joint(x=>x.lv),err=joint(x=>x.error);
 const Ii=[joint(x=>x.I[0]),joint(x=>x.I[1])], s=outer(Ii,Ii);
 const M=cols(eye(zero),(_,k)=>joint(x=>x.accum[k])), exact=cols(eye(zero),(_,k)=>joint(x=>x.exact[k]));
 const centered=sub(scale(exact,div(one,av)),scale(s,div(one,mul(av,av))));
 const lo=sub(scale(M,div(one,uv)),scale(s,div(one,mul(lv,lv))));
 const hi=sub(scale(M.map((x,k)=>a(x,eye(err)[k])),div(one,lv)),scale(s,div(one,mul(uv,uv))));
 test(psd(centered));test(psd(sub(centered,lo)));test(psd(sub(hi,centered)));test(minus(err,tr(sub(exact,M)))[0]>=0n);
}

// Accelerated inverse residual: independent recurrence versus expanded polynomial.
let chebyChecks=0;
const pmul=(a,b)=>Array.from({length:a.length+b.length-1},(_,j)=>sum(a.map((x,k)=>j>=k&&j-k<b.length?mul(x,b[j-k]):zero)));
const pval=(v,x)=>v.reduceRight((a,b)=>sum([mul(a,x),b]),zero);
let U0=[one],U1=[q(2),q(-2)];
for(let n=1;n<=12;n++){
 const den=q((n+1)**2),rr=pmul(U1,U1).map(x=>div(x,den)),gg=rr.slice(1).map(x=>minus(zero,x));
 if(!eq(rr[0],one))throw Error('polynomial inverse extension');
 for(let j=0;j<=128;j++){
  const x=q(j,128), y=minus(one,x), u=pval(U1,x), res=pval(rr,x), g=pval(gg,x);
  let a0=one,a1=mul(q(2),y);
  for(let k=1;k<n;k++)[a0,a1]=[a1,minus(mul(mul(q(2),y),a1),a0)];
  if(!eq(u,a1)||!eq(res,div(mul(u,u),den))||!eq(a(res,mul(x,g)),one))throw Error('Chebyshev polynomial replay');
  if(res[0]<0n||minus(one,res)[0]<0n||g[0]<0n||minus(div(one,den),mul(x,res))[0]<0n)throw Error('Chebyshev bound');
  chebyChecks+=7;
 }
 const next=pmul([q(2),q(-2)],U1).map((x,i)=>minus(x,U0[i]??zero));
 [U0,U1]=[U1,next];
}


let sharpChecks=0;
let T0=[one],T1=[one,q(-2)];
for(let n=1;n<=14;n++){
 if(n>=2){
  const fs=T1.map((x,i)=>div(minus(i===0?one:zero,x),q(2*n*n)));
  if(!eq(fs[0],zero)||!eq(fs[1],one))throw Error('weighted inverse extension');
  const g=fs.slice(2).map(x=>minus(zero,x));
  for(let j=0;j<=128;j++){
   const u=q(j,128), y=minus(one,mul(q(2),u));
   let z0=one,z1=y;
   for(let k=1;k<n;k++)[z0,z1]=[z1,minus(mul(q(2),mul(y,z1)),z0)];
   const res=pval(fs,u),g0=pval(g,u);
   if(!eq(res,div(minus(one,z1),q(2*n*n)))||!eq(res,mul(u,minus(one,mul(u,g0)))))throw Error('sharp inverse replay');
   if(res[0]<0n||g0[0]<0n||minus(u,res)[0]<0n||minus(q(1,n*n),res)[0]<0n)throw Error('minimax inequalities');
   sharpChecks+=6;
  }
 }
 const next=pmul([q(2),q(-4)],T1).map((x,i)=>minus(x,T0[i]??zero));
 [T0,T1]=[T1,next];
}


let absEnvelopeChecks=0;
let W0=[one],W1=[zero,q(2)], kpoly=[one,q(-1)];
for(let m=2;m<=16;m++){
 const w2=pmul(W1,W1), w4=pmul(w2,w2);
 if(w4.some((x,i)=>i%2&&x[0]))throw Error('kernel parity');
 const pp=w4.filter((_,i)=>i%2===0).map(x=>div(x,q(m**4)));
 const P=pp.reduceRight((A,b)=>{const t=pmul(A,kpoly);t[0]=a(t[0],b);return t},[zero]); // Entries in t^2
 const int=P.map((x,i)=>div(x,q(2*i+1))), Z=sum(int);
 if(minus(Z,q(3,8*m))[0]<0n)throw Error('kernel normalization lower bound');
 for(let j=0;j<=72;j++){
  const x=q(j,72),t=mul(x,x), ll=div(mul(t,pval(int,t)),Z), eps=m<=5?one:q(16,3*m);
  const uu=a(ll,mul(eps,minus(one,ll)));
  if(ll[0]<0n||minus(x,ll)[0]<0n||minus(uu,x)[0]<0n||minus(one,uu)[0]<0n)throw Error('absolute envelope range');
  absEnvelopeChecks+=4;
 }
 const next=pmul([zero,q(2)],W1).map((x,i)=>minus(x,W0[i]??zero)); [W0,W1]=[W1,next];
}


let sosChecks=0;
for(let d=2;d<=16;d++)for(let j=0;j<=64;j++){
 const y=q(j,64), x=minus(one,mul(y,y)), tt=minus(one,mul(q(2),x));
 let U=[one,mul(q(2),y)],T=[one,tt];
 for(let k=1;k<d;k++){U.push(minus(mul(mul(q(2),y),U[k]),U[k-1]));T.push(minus(mul(mul(q(2),tt),T[k]),T[k-1]))}
 const sos=mul(q(4,d*d),sum(Array.from({length:d-1},(_,k)=>mul(q(d-k-1),mul(U[k],U[k])))));
 const other=x[0]?div(minus(one,div(minus(one,T[d]),mul(q(2*d*d),x))),x):q(d*d-1,3);
 if(!eq(sos,other))throw Error('cancellation-free positive inverse');
 sosChecks++;
}

console.log({checks,sosChecks,absEnvelopeChecks,sharpChecks,chebyChecks, visitedReplicaPaths:visited, zeroFibers});
