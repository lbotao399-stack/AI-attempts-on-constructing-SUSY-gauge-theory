# Exact raw Pf reconstruction replay

Ordinary JavaScript; expected output [384,96]. The second count is verified reconstruction cases with zero original Pf body but nonzero raw two-leg coefficient, in generic skew fixtures. It checks the interpolation identity, not an interacting sign or the physical matrix inequalities.

```js
const P=1000003, mod=x=>((x%P)+P)%P;
const pf=A=>A.length?A[0].slice(1).reduce((s,x,k)=>{
 const I=A.map((_,i)=>i).filter(i=>i!==0&&i!==k+1);
 return mod(s+(k%2?-1:1)*x*pf(I.map(i=>I.map(j=>A[i][j]))));
},0):1;
const bin=(n,k)=>{let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return z};
let checks=0,singular=0;
for(const n of [4,6,8])for(let d=0;d<=n/2;d++)for(let q=0;q<32;q++){
 const mat=f=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>mod(i===j?0:i<j?f(i,j):-f(j,i))));
 const A=mat((i,j)=>q%4===0&&i<2?0:(i+1)*(j+7)+q*(i*j+j+2)+((i+j+q)%3===0?19:0));
 const C=mat((i,j)=>i%2===0&&j===i+1&&i<2*d?1:0);
 const B=mat((i,j)=>q%4===0?(i===0&&j===1?1:0):((2*i+1)*(j*j+q+2)-(2*j+1)*(i*i+q+2)));
 const F=a=>{const G=mat((i,j)=>A[i][j]+a*C[i][j]);return mod(pf(mat((i,j)=>G[i][j]+ B[i][j]))-pf(G))};
 const h=q+1;
 let raw=0;for(let j=1;j<=d+1;j++)raw=mod(raw+(j%2?1:-1)*bin(d+1,j)*F(j*h));
 if(raw!==F(0))throw Error([n,d,q,raw,F(0)]);
 checks++;if(!pf(A)&&F(0))singular++;
}
console.log([checks,singular]);
```
