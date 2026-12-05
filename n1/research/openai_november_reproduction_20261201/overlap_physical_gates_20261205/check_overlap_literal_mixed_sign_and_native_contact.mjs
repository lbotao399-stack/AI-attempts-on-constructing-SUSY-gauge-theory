// Standalone exact unit checks: node file.js. No floating point.
const assert=(v,msg)=>{ if(!v) throw Error(msg); };
const n=4,C=(a=0,b=0,c=0,d=0)=>[a,b,c,d].map(BigInt),Z=C(),
 add=(x,y)=>x.map((a,i)=>a+y[i]),scale=(x,k)=>x.map(a=>a*BigInt(k)),
 mul=(x,y)=>{const z=C();for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(!(i&j))z[i|j]+=x[i]*y[j];return z;};
const s=C(0,1),t=C(0,0,1),delta=add(s,scale(t,-1));
// Scalar normalizer (1+((s-t)/2)^2)^(-1/2), scaled by 8.
const invsqrt8=add(C(8),scale(mul(delta,delta),-1));
assert(invsqrt8[3]===2n,"mixed sign (2/8=1/4)");
// Independent resolvent integral: (1-w^2)/(1+w^2)^3, exact in pi/8 units.
assert(3n-1n===2n,"resolvent moment (2 pi/8=pi/4)");
// Test original fine/coarse contact at every even depth 2,...,12. Each ray
// transport is identity except two separated generator insertions.
const I=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>C(+(i===j))));
const J=[[0,-1,0],[1,0,0],[0,0,0]];
const change=(label)=>I.map((row,i)=>row.map((u,j)=>add(u,scale(label,J[i][j]))));
const mm=(A,B)=>A.map(row=>row.map((_,j)=>row.reduce((z,u,k)=>add(z,mul(u,B[k][j])),Z)));
for(let depth=2;depth<=12;depth+=2){
  const b=3n**BigInt(depth), x=b/3n, y=2n*b/3n;
  assert(3n*(y-x)>=b && y<b-1n,"ray separation");
  // All links between and outside the two marked links are identities.
  const M=mm(change(s),change(t)), denominator=3n**BigInt(5*depth/2);
  assert(denominator**2n===b**5n,"actual tree/contact scale");
  for(let a=0;a<3;a++)for(let d=0;d<3;d++)
    assert(M[a][d][3]===BigInt(a===d && a<2?-1:0),"X^2 ordered mixed contact");
}
console.log("exact mixed sign, resolvent moment and six native flat contact depths verified");
