const B=(n,k)=>{if(k>n)return 0n;let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n+1-j)/BigInt(j);return x;};
function conv(a,b){const z=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>z[i+j]+=x*y));return z;}
let count=0, extra=0;
const ck=x=>{if(!x)throw Error(count);count++;};
for(let d=2;d<=11;d++)for(let s=0;s<64;s++){
 const A=Array(8).fill(0n), F=Array(8).fill(0n);
 for(let h=0;h<5;h++){
  let a=[1n],f=[1n];const w=BigInt(h+1+s%5),D=BigInt(d);
  for(let i=0;i<7;i++){
   const q=BigInt(i>=2&&s%4===0?0:(s*(i+7)+19*i*i+23*h*(i+1)+h*h)%(d+1));
   a=conv(a,[D-q,q]);f=conv(f,[D,q]);
  }a.forEach((x,i)=>A[i]+=w*x);f.forEach((x,i)=>F[i]+=w*x);
 }
 let sum=0n;
 for(let j=0;j<8;j++){
  ck(F[j]===A.reduce((r,v,l)=>r+B(l,j)*v,0n));
  sum+=(-1n)**BigInt(j)*F[j];
  ck(j%2?sum<=A[0]:sum>=A[0]);
  if(j===3&&sum>0n&&F[1]>=F[0])extra++;
 }
 ck(sum===A[0]);
}
console.log({count,extra});
