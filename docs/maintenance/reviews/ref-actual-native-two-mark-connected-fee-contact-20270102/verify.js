// Exact coefficient test for distinct ordered occurrences and inherited mixed contact.
let count=0;
for(let n=1;n<=7;n++) for(let seed=0;seed<32;seed++){
const a=Array.from({length:n},(_,i)=>BigInt((seed+3*i)%7)),h=a.map((_,i)=>BigInt((seed+i+1)%5)),j=a.map((_,i)=>BigInt((seed+2*i+2)%6)),u=a.map((_,i)=>BigInt((seed+5*i+3)%8));
let b=[1n,0n,0n,0n];
for(let i=0;i<n;i++){let [v,x,y,z]=b;b=[v*a[i],x*a[i]+v*h[i],y*a[i]+v*j[i],z*a[i]+x*j[i]+y*h[i]+v*u[i]];}
let distinct=0n, inherited=0n;
for(let i=0;i<n;i++){let w=u[i];for(let k=0;k<n;k++)if(k!==i)w*=a[k];inherited+=w;
for(let l=0;l<n;l++)if(i!==l){let v=h[i]*j[l];for(let k=0;k<n;k++)if(k!==i&&k!==l)v*=a[k];distinct+=v;}}
if(b[3]!==inherited+distinct)throw Error("mixed recursion mismatch");
for(let t=1n;t<=3n;t++)for(let s=1n;s<=3n;s++){if(t*s*distinct>a.reduce((p,ai,i)=>p*(ai+t*h[i]+s*j[i]),1n))throw Error("positive majorant mismatch");count++;}
}
console.log(count+" exact mixed coefficient and positive marked-majorant checks");
