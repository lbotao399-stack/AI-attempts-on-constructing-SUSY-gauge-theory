import assert from 'node:assert/strict';
let checks=0;
for(let p=0;p<=8;p++){
 const a=5n-4n*2n**BigInt(p)+3n**BigInt(p);
 if(p===0)assert.equal(a,2n);
 if(p===1||p===3)assert.equal(a,0n);
 checks++;
}
for(let d=2;d<=128;d*=2)for(let i=0;i<d;i++)for(let a=0;a<d;a++){
 const lo=Math.ceil((-a-i)/d),hi=Math.floor((a-i)/d);
 let cnt=0;for(let j=-2;j<=2;j++)if(Math.abs(j*d+i)<=a)cnt++;
 assert.equal(cnt,Math.max(0,hi-lo+1));
 assert.ok(cnt*d<=2*a+d);checks+=2;
}
for(let length=1;length<=18;length++){
 // Synthetic spectral shell sum: for ν=1,2,3,4, low and all
 // cumulative dyadic error shells bounded by a fixed constant.
 for(let nu=1n;nu<=4n;nu++){
  const D=2n**(5n*BigInt(length));
  let sum=D;
  for(let j=0n;j<BigInt(length);j++)sum+=2n**(nu*(j+1n))*D/2n**(5n*j);
  assert.ok(sum<=(1n+2n**(nu+1n))*D);checks++;
 }
}
console.log(checks+" exact selected-Wick locality checks");