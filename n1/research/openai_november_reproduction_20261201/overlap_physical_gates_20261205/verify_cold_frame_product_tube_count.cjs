// Exact integer sanity check of the dyadic endpoint product count.
let checks=0;const ck=b=>{if(!b)throw Error(checks);checks++};
for(let n=2;n<=128;n++)for(let k=1;k<=2*n;k++){
 let direct=0,bin=0;
 for(let a=1;a<=n;a++)direct+=Math.min(n,Math.floor(k/a));
 for(let l=1;l<=n;l*=2){const hi=Math.min(n,2*l-1);bin+=(hi-l+1)*Math.min(n,Math.floor(k/l));}
 ck(direct<=bin);
 ck(bin<=k*(1+Math.ceil(Math.log2(n))));
}
console.log(checks+' exact single-band and product-collinearity checks');