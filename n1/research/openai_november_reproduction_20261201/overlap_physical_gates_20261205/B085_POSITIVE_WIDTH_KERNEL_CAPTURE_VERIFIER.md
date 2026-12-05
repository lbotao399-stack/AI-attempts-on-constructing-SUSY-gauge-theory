# Exact finite-field replay for B08.5 positive-width capture
Run the code below as JavaScript (no package imports). Expected count: 1440. Field F_p with p=1000003, adjoining i²=−1, which is irreducible since p=3 mod 4. This checks the determinant-squared identity for genuine normal GW-circle complex seeds with one kernel slot and real site projections; it is not a scientific sign test or an orientation proof. The companion note supplies the general accretive proof.

```js
const p=1000003;
const mod=x=>((x%p)+p)%p;
const pow=(x,e)=>{let a=1;while(e){if(e%2)a=mod(a*x);x=mod(x*x);e=Math.floor(e/2)}return a};
const inv=x=>{if(!mod(x))throw Error("zero inverse");return pow(mod(x),p-2)};
const add=(a,b)=>[mod(a[0]+b[0]),mod(a[1]+b[1])];
const mul=(a,b)=>[mod(a[0]*b[0]-a[1]*b[1]),mod(a[0]*b[1]+a[1]*b[0])];
const conj=a=>[a[0],mod(-a[1])];
function det(a){
  return [[0,1,2],[1,2,0],[2,0,1],[2,1,0],[1,0,2],[0,2,1]].reduce((s,v,i)=>{
    const y=mul(mul(a[0][v[0]],a[1][v[1]]),a[2][v[2]]);
    return add(s,i<3?y:y.map(x=>mod(-x)));
  },[0,0]);
}
let tested=0;
for(let b=2;b<=16;b++)for(let c=2;c<=7;c++)for(let k=1;k<=2;k++)for(let a=1;a<9;a++){
  const w=[k===1?1:0,mod(b),mod(c)], nw=mod(w.reduce((s,x)=>s+x*x,0));
  const P=w.map((x,i)=>w.map((y,j)=>mod((i===j?1:0)-mod(x*y)*inv(nw))));
  const G=P[0][0], t=[0,b+c,b*c];
  const DH=t.map((x,i)=>i===0?[0,0]:[inv(1+x*x),mod(x*inv(1+x*x))]);
  const A=P.map((row,i)=>row.map((x,j)=>add([mod(a*x),0],i===j?DH[i]:[0,0])));
  const de=det(A), v=[0,w[2],mod(-w[1])], nv=mod(v.reduce((s,x)=>s+x*x,0));
  const K=mod(-(t[1]*mod(v[1]**2)+t[2]*mod(v[2]**2))*inv(nv));
  const dHigh=mul(DH[1],DH[2]);
  const left=mul(de,conj(de))[0];
  const right=mod(mod(mod(mod(a*a)*mod(G*G))*mul(dHigh,conj(dHigh))[0])*mod((a+1)**2+mod(mod(a*a)*mod(K*K))));
  if(left!==right)throw Error(JSON.stringify([b,c,k,a,left,right]));
  tested++;
}
if(tested!==1440)throw Error(String(tested));
console.log(tested);
```
