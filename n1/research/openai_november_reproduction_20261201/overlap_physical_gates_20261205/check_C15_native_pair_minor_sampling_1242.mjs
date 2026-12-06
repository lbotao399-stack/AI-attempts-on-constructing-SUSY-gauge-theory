// Exact algebra check of charge-pair minor averaging; synthetic intertwiners.
const prime=1009, mod=x=>((x%prime)+prime)%prime;
function choose(n,k){if(k>n)return 0;let x=1;for(let i=1;i<=k;i++)x=x*(n+1-i)/i;return x}
function pf(A,ids=A.map((_,j)=>j)){
 if(!ids.length)return 1;
 return mod(ids.slice(1).reduce((z,j,k)=>z+(-1)**k*A[ids[0]][j]*pf(A,ids.slice(1).filter(i=>i!==j)),0));
}
function det(A){
 if(A.length===0)return 1;
 return mod(A[0].reduce((z,v,j)=>z+(-1)**j*v*det(A.slice(1).map(r=>r.filter((_,k)=>j!==k))),0));
}
let n=0;
const check=b=>{if(!b)throw Error(n);n++};
for(let M=2;M<=7;M++)for(let l=1;l<=Math.min(M,3);l++)for(let seed=0;seed<16;seed++){
 const W=Array.from({length:2*M},()=>Array(2*l).fill(0));
 for(let a=0;a<M;a++)for(let b=0;b<l;b++){
  let x=mod((a+3)*((a+7)*(b+5)+17*seed)+31*b*b+13), y=mod(10*a*a+(seed+3)*(b+1)*(a+11)+97);
  W[2*a][2*b]=x;W[2*a][2*b+1]=y;W[2*a+1][2*b]=mod(-y);W[2*a+1][2*b+1]=x;
 }
 const masks=Array.from({length:1<<M},(_,j)=>j), els=mask=>Array.from({length:M},(_,j)=>j).filter(j=>mask&(1<<j));
 const A=S=>Array.from({length:2*l},(_,i)=>Array.from({length:2*l},(_,j)=>mod(S.reduce((v,a)=>v+W[2*a][i]*W[2*a+1][j]-W[2*a+1][i]*W[2*a][j],0))));
 const minors=new Map(masks.filter(t=>els(t).length===l).map(t=>[t,det(els(t).flatMap(j=>[W[2*j],W[2*j+1]]))]));
 const total=pf(A(els((1<<M)-1)));
 const sums=Array(M+1).fill(0);
 for(const S of masks){
  const pairs=els(S),v=pf(A(pairs));sums[pairs.length]=mod(sums[pairs.length]+v);
  check(v===mod([...minors].reduce((z,[i,a])=>z+((i&S)===i?a:0),0)));
 }
 for(let q=0;q<=M;q++)check(mod(sums[q]*choose(M,l))===mod(total*choose(M,q)*choose(q,l)));
}
console.log(n);
