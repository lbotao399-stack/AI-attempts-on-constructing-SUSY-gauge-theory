const assert=require('assert');let c=0;
for(let text of [false,true])for(let b=-9;b<=9;b++)for(let a=-9;a<=9;a++)for(let p=0;p<=8;p++){
 const r=BigInt(p),g=BigInt(b),d=BigInt(a),w=text?r-1n:-1n,t=text?r*g:0n,td=text?r*d:0n;
 assert(g+w*g===t);assert(d+w*d===td);c+=2
}
console.log('PASS '+c+' exact shared-measure mark identities');