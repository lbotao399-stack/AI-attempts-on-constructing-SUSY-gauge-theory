const assert=require('assert');let c=0;
const phase=(a,b)=>a===b?-1:1;
for(const a of [false,true])for(const b of [false,true])for(const r of [-1,1])for(let x=-8;x<=8;x++){
 const allowed=phase(a,b)*x===r*x;
 if(a!==b&&r===-1&&allowed)assert(x===0);
 if(a===b&&r===1&&allowed)assert(x===0);c++;
}
console.log('PASS '+c+' exact two-slot phase-character checks');