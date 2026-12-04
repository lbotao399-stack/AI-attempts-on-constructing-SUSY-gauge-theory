// Exact integer checks for the original midpoint algebra.
// This checks abstract finite-dimensional traces; it is not a lattice measurement.
let seed=17, checks=0;
const rand=(n)=>(seed=(48271*seed)%2147483647,BigInt(seed%n));
const one=1n, den=8n;
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const det3=(a)=>a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);
for(let r=0;r<1000;r++){
  const v=Array.from({length:4},()=>rand(31)-15n);
  const s=Array.from({length:4},()=>rand(Number(den+1n)));
  const u=Array.from({length:4},()=>rand(17)-8n);
  // Common scaling: use integer S nodes; turn S/den into a positive contraction in physics.
  const a=Array.from({length:5},(_,k)=>v.map((x,i)=>x*s[i]**BigInt(k)));
  const mu=a.map(x=>dot(v,x));
  const B=v.map((_,i)=>v.map((_,j)=>a[0][i]*a[2][j]+a[2][i]*a[0][j]-2n*a[1][i]*a[1][j])); // 2B
  const tr=B.reduce((z,row,i)=>z+row[i],0n);
  const tr2=B.reduce((z,row)=>z+dot(row,row),0n);
  const elementary3=B.reduce((z,row,i)=>z+B.reduce((zz,_,j)=>j<=i?zz:zz+B.reduce((zzz,_,k)=>k<=j?zzz:zzz+det3([i,j,k].map(h=>[i,j,k].map(l=>B[h][l]))),0n),0n),0n);
  const H=[0,1,2].map(i=>[0,1,2].map(j=>mu[i+j]));
  const g=dot(v,u)*dot(a[2],u)-dot(a[1],u)**2n;
  const b=v.map((x,i)=>(den-s[i])*x), c=v.map((x,i)=>(den-s[i])**2n*x);
  if(tr||tr2!==2n*(mu[0]*mu[4]+3n*mu[2]**2n-4n*mu[1]*mu[3])||elementary3!==2n*det3(H)||g!==dot(v,u)*dot(c,u)-dot(b,u)**2n)throw Error('moment/cubic/double commutator disagreement');
  checks+=4;
}
console.log(checks);
