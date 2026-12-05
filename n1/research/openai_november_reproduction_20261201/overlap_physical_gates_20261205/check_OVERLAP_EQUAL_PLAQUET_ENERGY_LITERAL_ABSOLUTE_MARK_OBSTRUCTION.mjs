let K=0;
const mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]];
const inv=x=>[x[0],-x[1]];
for(let m=2n;m<=40n;m++)for(let n=1n;n<m;n++){
 let z=[m*m-n*n,2n*m*n],d=m*m+n*n,z2=mul(z,z);
 let cub=2n*z[1]*d-z2[1]; if(cub!==2n*z[1]*(d-z[0])||cub<=0n)throw Error("nonzero averaged literal sine");
 for(let j=1n;j<=9n;j++){
  const t=[j*j-1n,2n*j],dt=j*j+1n;
  const q=mul(mul(mul(z,t),inv(z)),inv(t));
  if(q[0]!==d*d*dt*dt||q[1]!==0n)throw Error("unchanged commuting plaquette");
  K++;
 }
}
for(let N=6;N<=102;N+=6)for(const s of [-1,1]){
 const shift=(x)=>x.map((_,i)=>{const j=i-s;return j<0?-x[N-1]:j===N?-x[0]:x[j]});
 for(let i=0;i<N;i++){
  const e=Array.from({length:N},(_,j)=>+(i===j));let j=e.slice(),v=e.slice();
  for(let k=1;k<N;k++){j=shift(j);v=v.map((y,k)=>y+j[k]);}
  let w=shift(v);
  if(v.some((y,k)=>y-w[k]!==2*e[k]))throw Error("exact AP geometric inverse");
  for(let r=0;r<N;r++)if(r!==i && Math.abs(v[r])!==1)throw Error("physical open arc amplitude");
  K+=N;
 }
}
console.log(K+" exact Cartan curvature and both-arc AP inverse identities");
