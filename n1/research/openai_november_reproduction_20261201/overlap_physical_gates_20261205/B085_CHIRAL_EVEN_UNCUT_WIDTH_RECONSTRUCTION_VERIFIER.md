# Exact chiral raw Pf polynomial replay

Ordinary JavaScript, expected [360,36,61]: parity identities, retained-input highest even coefficient exact vanishings, and nonzero raw unshifted fixtures. These exact modular fixtures test the exterior-algebra claims, not the physical sign or application of A09.

```js
const P=1000003, mod=x=>((x%P)+P)%P;
const pf=A=>A.length ? A[0].slice(1).reduce((s,x,k)=>{
 const I=A.map((_,i)=>i).filter(i=>i!==0&&i!==k+1);
 return mod(s+(k%2?-1:1)*x*pf(I.map(i=>I.map(j=>A[i][j]))));
},0) : 1;
const bin=(n,k)=>{let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return z};
let parity=0,top=0,oddInput=0;
for(const n of [4,8,12])for(let d=1;d<=n/4;d++)for(let family=0;family<6;family++){
 const m=n/2, retained=i=>i%m<2*d, same=(i,j)=>(i<m)===(j<m);
 const mat=f=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>mod(i===j?0:i<j?f(i,j):-f(j,i))));
 const C=mat((i,j)=>same(i,j)&&i%2===0&&j===i+1&&retained(i)?1:0);
 const W=mat((i,j)=>same(i,j)?0:((i*j+i+2*j+family+1)%5===0?0:(i+1)*(j+7)+family*(i*j+j+2)));
 const randX=i=>i<m?(i+2)*(family+3):0, randY=j=>j>=m?(j*j+family+5):0;
 for(let kind=0;kind<2;kind++){
   const B=mat((i,j)=>same(i,j)?0:(kind===1&&!retained(i)?0:randX(i)*randY(j)));
   const F=u=>{const A=mat((i,j)=>W[i][j]+u*C[i][j]);return mod(pf(mat((i,j)=>A[i][j]+B[i][j]))-pf(A));};
   for(const u of [1,2,3,17,113]){if(F(u)!==F(-u))throw Error("parity");parity++}
   // Degree check uses x=u² nodes and rational divided differences modulo P.
   if(kind===1){
     const xs=Array.from({length:d+1},(_,i)=>i*i), ys=xs.map((_,i)=>F(i));
     const pw=(a,k)=>{let r=1;for(a=mod(a);k;k=Math.floor(k/2),a=mod(a*a))if(k%2)r=mod(r*a);return r};
     let leading=0;for(let i=0;i<=d;i++){
       let denom=1;for(let j=0;j<=d;j++)if(j!==i)denom=mod(denom*(xs[i]-xs[j]));
       leading=mod(leading+ys[i]*pw(denom,P-2));
     }
     if(leading)throw Error("retained kills top");top++;
   }
   if(F(0))oddInput++;
 }
}
console.log([parity,top,oddInput]);
```
