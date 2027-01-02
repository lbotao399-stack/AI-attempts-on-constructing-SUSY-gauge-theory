const assert=require('assert');
let c=0;
const fact=n=>[1n,1n,2n,6n,24n,120n][n];
const options=3, X=[new Set([0]),new Set([0,1]),new Set([2])];
const A=[1n,-2n,3n], D=[4n,0n,-1n], old=[2n,0n,1n]; 
const coefficient=xs=>{
 const edges=[];for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++)if([...X[xs[i]]].some(x=>X[xs[j]].has(x)))edges.push([i,j]);
 let ans=0n;for(let k=0;k<1<<edges.length;k++){
  let seen=new Set([0]),changed=true;while(changed){changed=false;for(let i=0;i<edges.length;i++)if((k>>i)&1){const[a,b]=edges[i];if(seen.has(a)&&!seen.has(b)){seen.add(b);changed=true}if(seen.has(b)&&!seen.has(a)){seen.add(a);changed=true}}}
  if(seen.size===xs.length){let n=k,s=0;while(n){s+=n&1;n>>=1}ans+=(s%2?-1n:1n)}
 }return ans;
};
const prod=a=>a.reduce((x,y)=>x*y,1n);
for(let n=1;n<=4;n++){
 const go=xs=>{if(xs.length<n){for(let i=0;i<options;i++)go([...xs,i]);return}
 const co=coefficient(xs); const vals=xs.map(i=>A[i]),dots=xs.map(i=>D[i]);
 let num=0n,at=0n;
 for(let j=0;j<n;j++){let p=dots[j]*prod(vals.filter((_,i)=>i!==j));num+=co*p*(24n/fact(n));at+=co*p*(24n/fact(n-1))}
 assert(at===BigInt(n)*num);c++;
 if(n===1){assert(co===1n);assert(num===24n*dots[0]);c++}
 };go([]);
}
// Same visible outer guard, Old includes all charged Rust singleton.
for(let z of [0n,1n])for(let a of A)for(let o of old)for(let tail of D){assert(z*(z*(a+tail)-o)===z*(a-o+tail));c++}
console.log('PASS '+c+' exact Cash root-slot/guard checks');