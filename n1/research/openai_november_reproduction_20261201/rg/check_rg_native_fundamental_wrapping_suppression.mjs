import assert from 'node:assert/strict';
let checks=0;const ok=x=>{assert(x);checks++;};const eq=(a,b)=>{assert.deepStrictEqual(a,b);checks++;};
ok(4n*53n*160000n<400n**3n);
for(let k=1n;k<=4096n;k++){ok((4n*k+16n)**4n<=160000n*k**4n);
 if(k>=8n)for(const beta of [96n,144n,1000n])ok(4n*(beta+6n*k+2n)<=beta*k);
}
const rng=n=>Array.from({length:n},(_,i)=>i),mod=(x,n)=>(x%n+n)%n;
for(let N=36;N<=600;N++)for(let k=1;k<=Math.min(50,Math.floor((N-8)/2));k++){
 const b=2*k+8;let M=1;while(2*M*b<=N)M*=2;
 ok(M*b<=N);ok(2*M*b>N);
 let lo=[0,0,0,0],hi=[0,0,0,0],x=[0,0,0,0];
 for(let i=0;i<k;i++){const j=(i+3*k)%4;x[j]+=(i%7<5?1:-1);lo[j]=Math.min(lo[j],x[j]);hi[j]=Math.max(hi[j],x[j]);}
 ok(hi.every((v,i)=>v-lo[i]+4<b));
}
for(let N=4;N<=9;N++){
 const ids=rng(N);
 const p=(x,y,z,w)=>Number(x===0&&y===0) ^ Number(mod(x+y+z+w,N)===0&&w===0) ^ Number(mod(x+y+z+w-1,N)===0&&w===0);
 for(let z of ids)for(let w of ids)eq(ids.flatMap(x=>ids.map(y=>p(x,y,z,w))).reduce((a,b)=>a^b,0),1);
 ok(ids.flatMap(x=>ids.flatMap(y=>ids.flatMap(z=>ids.map(w=>p(x,y,z,w))))).reduce((a,b)=>a+b,0)>=N*N);
}
console.log(checks+" exact fundamental wrapping checks");
