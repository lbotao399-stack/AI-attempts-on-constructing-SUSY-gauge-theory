// Exact principal-root-gauge word identities with a finite cyclic root selector.
const p=1013,N=5,d=4,mod=x=>((x%p)+p)%p, eye=[1,0,0,0];
const cm=(x,e)=>{let q=1;while(e){if(e&1)q=mod(q*x);x=mod(x*x);e>>=1;}return q;};
const iv=x=>{if(!mod(x))throw Error("zero inverse");return cm(mod(x),p-2);};
function mul(x,y){const [a,b,c,d]=x,[e,f,g,h]=y;return [a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(mod);}
const bar=x=>[x[0],mod(-x[1]),mod(-x[2]),mod(-x[3])];
const mp=(X,n)=>{let q=eye;while(n){if(n&1n)q=mul(q,X);X=mul(X,X);n>>=1n;}return q;};
const ord=BigInt(p)*(BigInt(p)**2n-1n);let a=0n;while((1n+a*ord)%BigInt(N))a++;const power=(1n+a*ord)/BigInt(N);
if((BigInt(N)*power-1n)%ord)throw Error("root selector");
const root=x=>mp(x,power);
const points=Array.from({length:N**d},(_,i)=>Array.from({length:d},(_,j)=>Math.floor(i/N**j)%N));
const id=x=>x.reduceRight((a,b)=>N*a+b,0);
const shift=(a,j,s=1)=>a.map((x,i)=>i===j?(x+s+N)%N:x);
let seed=13,checks=0, moved=0,seams=0;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
function qq(){while(true){const x=[rnd(),rnd(),rnd()],k=mod(x.reduce((s,a)=>s+a*a,0));if(k===p-1)continue;const f=iv(1+k);return [mod((1-k)*f),...x.map(a=>mod(2*a*f))];}}
function ck(a,b,t){if(a.some((x,i)=>x!==b[i]))throw Error(t);checks++;}
let U=points.map(()=>Array.from({length:d},qq));
const link=(U,x,j)=>U[id(x)][j];
function P(U,x,i,s){let b=x,y=eye;for(let k=0;k<s;k++){y=mul(y,link(U,b,i));b=shift(b,i);}return y;}
function plaq(U,x,i,j){return mul(mul(mul(link(U,x,i),link(U,shift(x,i),j)),bar(link(U,shift(x,j),i))),bar(link(U,x,j)));}
for(let i=0;i<d;i++){
 const H=points.map(x=>x.slice(0,i+1).every(y=>y===0)?P(U,x,i,N):null);
 const T=H.map(h=>h&&root(h));
 for(let n=0;n<H.length;n++)if(H[n]){ck(mp(T[n],BigInt(N)),H[n],"root");ck(mp(H[n],ord),eye,"group exponent");}
 const start=x=>x.map((y,j)=>j<=i?0:y);
 const g=points.map(x=>mul(bar(mp(T[id(start(x))],BigInt(x[i]))),P(U,start(x),i,x[i])));
 const Ug=points.map((x,r)=>U[r].map((u,j)=>mul(mul(g[r],u),bar(g[id(shift(x,j))]))));
 for(const x of points){
  const b=start(x), ix=id(b);
  if(x.slice(0,i).every(y=>y===0)) {ck(link(Ug,x,i),T[ix],"spread i-th holonomy on base slice");if(x[i]===N-1)seams++;}
  if(x.slice(0,i+1).every(y=>y===0)){
   ck(mul(bar(mp(T[ix],BigInt(N))),P(U,x,i,N)),eye,"periodic gauge");
   for(let j=i+1;j<d;j++){
    const nb=shift(b,j);
    const cb=mul(mul(link(U,b,j),H[id(nb)]),bar(link(U,b,j)));
    ck(root(cb),mul(mul(link(U,b,j),T[id(nb)]),bar(link(U,b,j))),"root equivariance");
    let Q=link(U,b,j);
    for(let s=0;s<N;s++){
     const x=shift(b,i,s), xb=shift(nb,i,s),Ps=P(U,b,i,s),Ps2=P(U,nb,i,s);
     ck(Q,mul(mul(Ps,link(U,x,j)),bar(Ps2)),"ribbon exact");
     ck(link(Ug,x,j),mul(mul(bar(mp(T[ix],BigInt(s))),Q),mp(T[id(nb)],BigInt(s))),"transverse chart exact");
     Q=mul(mul(mul(Ps,plaq(U,x,i,j)),bar(Ps)),Q);moved++;
    }
    ck(Q,mul(mul(H[ix],link(U,b,j)),bar(H[id(nb)])),"cycle conjugate ribbon");
   }
  }
  for(let j=0;j<d;j++)for(let k=j+1;k<d;k++)
   ck(plaq(Ug,x,j,k),mul(mul(g[id(x)],plaq(U,x,j,k)),bar(g[id(x)])),"actual plaquette conjugation");
 }
 U=Ug;
}
console.log(JSON.stringify({checks,nativeTorus:N**d,seams,ribbonSteps:moved,prime:p,rootPower:String(power)}));
