import assert from 'node:assert/strict';
let checks=0;
const C=(b)=>{assert.ok(b);checks++}, eq=(a,b)=>{assert.equal(a,b);checks++};
const sum=a=>a.reduce((p,q)=>p+q,0n), prod=a=>a.reduce((p,q)=>p*q,1n);
const mul=(a,b)=>Array.from({length:a.length+b.length-1},(_,k)=>sum(a.map((v,i)=>v*(b[k-i]??0n))));
const val=(p,x)=>p.reduceRight((a,v)=>a*x+v,0n);
const dot=(a,b)=>sum(a.map((v,i)=>v*b[i]));
const det=a=>a.length===1?a[0][0]:sum(a[0].map((x,j)=>(j%2?-1n:1n)*x*det(a.slice(1).map(row=>row.filter((_,i)=>i!==j)))));
function* subs(n,k,start=0){
 if(!k){yield [];return;}
 for(let j=start;j<=n-k;j++)for(const v of subs(n,k-1,j+1))yield [j,...v];
}
const V=x=>prod(x.flatMap((v,j)=>x.slice(0,j).map(u=>v-u)));
for(let q=2;q<=6;q++)for(let b=1;b<=34;b++){
 const N=BigInt(b), n=q+2;
 const nodes=Array.from({length:n},(_,j)=>6n*BigInt(j-q)+BigInt((j+b)%3)-2n);
 const w=nodes.map((_,j)=>BigInt((j*b+2*b+3)%17+1));
 const m=Array.from({length:2*n+1},(_,j)=>sum(nodes.map((x,i)=>w[i]*x**BigInt(j))));
 const mat=Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>m[i+j]));
 const exterior=sum([...subs(n,q)].map(S=>prod(S.map(i=>w[i]))*V(S.map(i=>nodes[i]))**2n));
 eq(det(mat),exterior);
 let nums=[],denoms=[];
 for(let i=0;i<q;i++){
  const l=nodes[i]-1n,u=nodes[i]+1n;
  let R=[1n];for(let j=0;j<n;j++)if(j!==i)R=mul(R,[-nodes[j],1n]);
  const pol=mul([-l*u,l+u,-1n],mul(R,R));
  const Qmax=sum(R.map((r,k)=>(r<0n?-r:r)*(1n+(nodes[i]<0n?-nodes[i]:nodes[i]))**BigInt(k)))**2n;
  const L=R.map((_,k)=>R.map((_,j)=>(l+u)*m[k+j+1]-m[k+j+2]-l*u*m[k+j]));
  const local=dot(R,L.map(row=>dot(row,R)));
  eq(local,dot(pol,m.slice(0,pol.length)));
  eq(local,w[i]*val(pol,nodes[i]));
  C(local>0n&&local<=w[i]*Qmax);
  for(let j=0;j<n;j++)if(i!==j)C(val(pol,nodes[j])<=0n);
  C(Qmax>0n);nums.push(local);denoms.push(Qmax);
 }
 const gap=nodes.slice(1,q).reduce((a,x,j)=>{const y=x-nodes[j]-2n;return y<a?y:a},100n);
 C(gap>0n);
 const trace=sum(mat.map((r,j)=>r[j]));
 C(trace>0n);
 C(det(mat)*prod(denoms)>=prod(nums)*gap**BigInt(q*(q-1)));
 // Realized mixture with all windows present, versus one losing rank at q=q+2.
 const full=Array.from({length:n+1},(_,i)=>Array.from({length:n+1},(_,j)=>m[i+j]??0n));
 // Degree-n annihilator certifies rank loss without evaluating a large determinant.
 const zero=nodes.reduce((p,x)=>mul(p,[-x,1n]),[1n]);
 for(const row of full)eq(dot(row,zero),0n);
 // A localizing quadratic on a window with no mass cannot certify positive.
 const l=nodes[0]+1n, u=nodes[0]+2n;
 for(let j=0;j<q;j++)C((l+u)*m[2*j+1]-m[2*j+2]-l*u*m[2*j]<=0n);
}
console.log({checks,fixtures:170});
