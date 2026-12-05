// Exact rational AP half-chain and its differentiated kernel.
const P=1009,m=x=>((x%P)+P)%P;
const pow=(a,n)=>{let z=1;for(;n;n>>=1,a=m(a*a))if(n&1)z=m(z*a);return z;};
const inv=x=>{if(!m(x))throw Error("zero modular pivot");return pow(m(x),P-2);};
const A=(x,y)=>[m(x[0]+y[0]),m(x[1]+y[1])],N=x=>x.map(t=>m(-t)),M=(x,y)=>[m(x[0]*y[0]),m(x[0]*y[1]+x[1]*y[0])],I=x=>{const u=inv(x[0]);return [u,m(-x[1]*u*u)];};
const zero=[0,0],one=[1,0];
function half(Nn,w,B){
 const h=[zero];for(let i=1;i<Nn/2;i++)h.push(zero);h[Nn/2]=zero;
 for(let j=Nn/2-1;j>=1;j--)h[j]=M(w,I(A(B,N(M(w,h[j+1])))));
 const g=[I(A(B,N(M([2,0],M(w,h[1])))))];
 for(let i=1;i<=Nn/2;i++)g[i]=M(h[i],g[i-1]);
 return t=>{const k=Math.floor(t/Nn),j=t-k*Nn;let q=j<=Nn/2?g[j]:N(g[Nn-j]);return k%2?N(q):q;};
}
let checked=0,fixtures=0,zc=0;
const ck=(x,y)=>{if(m(x-y))throw Error("bad AP recurrence or derivative");checked++;};
for(const T of [6,12,18,24,36,48])for(let a=1;a<=24;a++)for(let b=1;b<=16;b++){
 const w=[m(a*inv(b)),1], B=A(one,M(w,w));let H;
 try{H=half(T,w,B);}catch(e){if(!String(e).includes("zero modular pivot"))throw e;continue;}fixtures++;
 for(let k=0;k<T;k++){
  const g=H(k),mp=A(H(k-1),H(k+1)),E=A(M(B,g),N(M(w,mp)));
  ck(E[0],+(k===0));ck(E[1],0);ck(H(k+T)[0],-g[0]);ck(H(k+T)[1],-g[1]);
  if(a===b){ck(g[0],(T-2*k)*inv(4));zc++;}
 }
}
console.log({checked,fixtures,zeroMassControls:zc,prime:P});
