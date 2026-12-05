// This checks exact cubical cochain algebra, not the external continuum index theorem.
const assert=require('node:assert/strict');
const planes=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)planes.push([i,j]);
let tests=0,seed=217;const rand=k=>(seed=seed*48271%2147483647)%k;
const parity=x=>(x%2+2)%2;
for(const N of [3,4,5,6,9])for(let run=0;run<5;run++){
 const D=N*N,m=run===0?[1,0,0,0,0,1]:planes.map(()=>rand(3)-1),A=new Map();
 const bump=(x,i)=>x.map((v,j)=>i===j?(v+1)%N:v);
 const key=(x,i)=>x.join(',')+':'+i;
 const pd=(x,i,j,fun)=>fun(x,i)+fun(bump(x,i),j)-fun(bump(x,j),i)-fun(x,j);
 function theta(x,i){
  let a=0;
  for(let k=0;k<planes.length;k++){
   const [u,v]=planes[k];
   if(i===u)a-=m[k]*x[v];
   if(i===v && x[v]===N-1)a+=m[k]*x[u]*N;
  }
  return a-D*Math.floor((a+D/2)/D);
 }
 const points=[];for(let a=0;a<N;a++)for(let b=0;b<N;b++)for(let c=0;c<N;c++)for(let d=0;d<N;d++)points.push([a,b,c,d]);
 for(const x of points)for(let i=0;i<4;i++)A.set(key(x,i),rand(2));
 const z=(x,i)=>A.get(key(x,i));
 const B=(x,i,j)=>{const k=planes.findIndex(([u,v])=>u===i&&v===j);const v=pd(x,i,j,theta)-m[k];assert.equal(v%D===0,true);tests++;return v/D;};
 const Bshift=(x,i,j)=>B(x,i,j)+pd(x,i,j,z);
 for(const x of points){
  for(const [i,j] of planes){
   const k=planes.findIndex(([u,v])=>u===i&&v===j);
   assert.equal(pd(x,i,j,theta)+D*B(x,i,j)-m[k],2*D*B(x,i,j));tests++;
   assert.equal(parity(Bshift(x,i,j)-B(x,i,j)),parity(pd(x,i,j,z)));tests++;
  }
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){
   const dB=Bshift(bump(x,i),j,k)-Bshift(x,j,k) - Bshift(bump(x,j),i,k)+Bshift(x,i,k)+Bshift(bump(x,k),i,j)-Bshift(x,i,j);
   assert.equal(dB,0);tests++;
  }
 }
 for(let l=0;l<planes.length;l++){
  let s=0;const [i,j]=planes[l];
  for(let a=0;a<N;a++)for(let b=0;b<N;b++){
   const x=[0,0,0,0];x[i]=a;x[j]=b;s+=Bshift(x,i,j);
  }
  assert.equal(s+m[l],0);tests++;
 }
 const h=m[0]*m[5]-m[1]*m[4]+m[2]*m[3];
 const lifted=m.map(x=>x+2*(rand(5)-2));
 assert.equal(parity(h),parity(lifted[0]*lifted[5]-lifted[1]*lifted[4]+lifted[2]*lifted[3]));tests++;
}
console.log({tests});
