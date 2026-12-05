const p=1000003,m=x=>(x%p+p)%p; 
function inv(x){x=m(x);if(!x)throw Error('zero');let y=1,e=p-2;while(e){if(e%2)y=m(y*x);x=m(x*x);e=Math.floor(e/2)}return y}
function pow(x,e){if(e<0)return pow(inv(x),-e);let y=1;while(e){if(e%2)y=m(y*x);x=m(x*x);e=Math.floor(e/2)}return y}
let n=0;const eq=(a,b)=>{if(m(a)!==m(b))throw Error('mismatch '+a+' '+b);n++};
for(let L=3;L<=120;L++){
 const N=12*L,h=Array.from({length:N},(_,j)=>(j<3*L||j>=9*L)?1:-1);
 for(const [j,v] of [[4*L,1],[6*L,1],[1,-1],[2,-1]])h[j]=h[N-1-j]=v;
 const g=h.map((_,j)=>h[(j+6*L)%N]);
 eq(h.reduce((a,b)=>a+b,0),0);eq(g.reduce((a,b)=>a+b,0),0);
 for(let j=0;j<N;j++){eq(h[j],h[N-1-j]);eq(g[j],g[N-1-j]);}
 for(const j of [0,4*L]){eq(h[j],1);eq(g[j],1);}
 let P=h.slice(0,4*L+1).reduce((a,b)=>a+b,0),Q=g.slice(0,4*L+1).reduce((a,b)=>a+b,0);
 eq(P,2*L-3);eq(Q,-2*L+5);
 for(let k=1;k<=7;k++){
  const x=m((k+3)*inv(k+2)),f=h.map(s=>pow(x,s)),G=g.map(s=>pow(x,s));
  const total=f.reduce((a,b)=>m(a*b),1);eq(total,1);
  const arcprod=(a,s,l)=>{let out=1;for(let i=0;i<l;i++)out=m(out*a[(i+s)%N]);return out};
  const t=m(inv(arcprod(f,0,4*L+1))*inv(2)),u=m(inv(arcprod(G,0,4*L+1))*inv(2));
  eq(m(u*inv(t)),pow(x,4*L-8));
  for(const ell of [1,3,4*L+1,N]){
   let product=1,rolling=arcprod(f,0,ell);
   for(let j=0;j<N;j++){product=m(product*rolling);rolling=m(m(rolling*inv(f[j]))*f[(j+ell)%N]);}
   eq(product,pow(total,ell));
  }
 }
}
console.log('passed '+n+' exact reflected pair, matched-mark, AP ratio and orbit-product assertions');

// passed 180068 exact reflected pair, matched-mark, AP ratio and orbit-product assertions
