// Exact finite scalar-ledger and 1/|X| rooted redistribution.
let count=0;const n=7;
const fac=5040n;
for(let flags=0;flags<1<<n;flags++)for(let seed=0;seed<16;seed++){
 let orig=0n,glob=0n,force=0n,regular=0n;
 for(let x=1;x<1<<n;x++){
  let p=BigInt((x*37+seed*19)%23-11),r=BigInt((x*11+seed*7)%31-15),k=0;
  for(let i=0;i<n;i++) if(x&(1<<i))k++;
  glob+=fac*p;
  if(x&flags)force-=fac*p;
  else{orig+=fac*(p+r);for(let i=0;i<n;i++)if(x&(1<<i))regular+=(fac/BigInt(k))*r;}
 }
 if(orig!==glob+force+regular)throw Error("mixed ledger mismatch");count++;
}
console.log(count+" exact mask and physical-root scalar redistribution comparisons");
