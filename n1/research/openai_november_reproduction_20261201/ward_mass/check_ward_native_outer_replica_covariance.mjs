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
console.log({checks, visitedReplicaPaths:visited, zeroFibers});
