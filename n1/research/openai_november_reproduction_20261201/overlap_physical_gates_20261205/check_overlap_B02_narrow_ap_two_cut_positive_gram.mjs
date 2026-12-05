// Exact SO(3) adjoint rotations from integer rational unit-quaternion numerators.
const coords=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)for(let z=-2;z<=2;z++)coords.push([BigInt(x),BigInt(y),BigInt(z)]);
function quaternion(a){const s=a.reduce((v,x)=>v+x*x,0n);return [1n-s,...a.map(x=>2n*x),1n+s];}
function rotation([w,x,y,z,d]){return [[[d*d-2n*(y*y+z*z),2n*(x*y-z*w),2n*(x*z+y*w)],[2n*(x*y+z*w),d*d-2n*(x*x+z*z),2n*(y*z-x*w)],[2n*(x*z-y*w),2n*(y*z+x*w),d*d-2n*(x*x+y*y)]],d*d];}
const gamma=[1n,1n,-1n,-1n], C=[[0n,0n,1n,0n],[0n,0n,0n,1n],[-1n,0n,0n,0n],[0n,-1n,0n,0n]];
const mult=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
const R=C.map((r,i)=>r.map(x=>-gamma[i]*x));
const pf=a=>a[0][1]*a[2][3]-a[0][2]*a[1][3]+a[0][3]*a[1][2];
let count=0;
for(let n=0;n<coords.length;n++)for(let cut=0;cut<2;cut++){
 const [O,den]=rotation(quaternion(coords[(n+7*cut)%coords.length]));
 const slots=cut?[2,3]:[0,1], ap=cut?-1n:1n;
 const V=mult(R,C).map(row=>row.map((v,j)=>slots.includes(j)?-ap*v:0n));
 let diagonal=0n;
 for(let a=0;a<3;a++)for(let b=0;b<3;b++){
  const A=Array.from({length:4},()=>[0n,0n,0n,0n]);
  for(let i=0;i<2;i++)for(let j=0;j<2;j++)A[i][j+2]=V[slots[i]][slots[j]]*O[a][b];
  diagonal-=pf(A);
  if(C[slots[0]][slots[1]]!==0n)throw Error('same-half');
  const off=Array.from({length:4},()=>[0n,0n,0n,0n]);if(pf(off)!==0n)throw Error('different seam');
  count+=2;
 }
 if(diagonal!==3n*den*den)throw Error('diagonal');
 count++;
}
console.log(count);