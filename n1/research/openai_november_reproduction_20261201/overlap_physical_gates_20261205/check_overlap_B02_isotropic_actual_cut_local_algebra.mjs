// Exact checks for the two local algebra reductions behind the isotropic cut lemma.
let n=0;const D=30n;
for(let h=1n;h<60n;h++)for(let k=0n;k<61n;k++){
 const w=Array.from({length:4},(_,j)=>(h*17n+k*k+19n*BigInt(j)+k*BigInt(j+2))%61n);
 const sum=w.reduce((a,b)=>a+b,0n);
 const lhs=(sum-h)**2n+w.reduce((a,b)=>a+b*(2n*D-b),0n);
 let pair=0n; for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)pair+=w[i]*w[j];
 const rhs=h*h+2n*(D-h)*sum+2n*pair, g=h<D?h:2n*D-h;
 if(lhs!==rhs||lhs<g*g)throw Error('Wilson free gap');
 n++;
}
const S=61;
const step=(v,d,b)=>v.map((_,i)=>d[i]*v[i]+(i?v[i-1]*b[i-1]:0n)+(i+1<S?v[i+1]*b[i]:0n));
for(let seed=0;seed<64;seed++)for(let m=1;m<=9;m++){
 let radius=2*m+1,d=Array.from({length:S},(_,i)=>BigInt((i*i+11*seed)%5-2)), b=Array.from({length:S-1},(_,i)=>BigInt((3*i+seed)%7-3));
 const center=30, dx=d.map((x,i)=>Math.abs(i-center)>radius?x+4n:x),
 bx=b.map((x,i)=>Math.min(Math.abs(i-center),Math.abs(i+1-center))>=radius?x+7n:x);
 let v=d.map((_,i)=>i===center?1n:0n), w=[...v];
 for(let j=1;j<=radius;j++){v=step(v,d,b);w=step(w,dx,bx);if(v[center]!==w[center])throw Error('same local polynomial');n++;}
}
console.log(n);