// Finite translation-label mixture and physical majority counting replay.
const n=9, R=Array.from({length:n},(_,i)=>i);
const mod=(x,N)=>((x%N)+N)%N;
const wt=dx=>dx===0?3n:(dx===1||dx===n-1)?1n:0n;
const abs=x=>x<0n?-x:x;
const opts=x=>R.filter(c=>wt(mod(x-c,n))>0n);
let checks=0;const check=b=>{if(!b)throw Error("native-label fixture");checks++;};
for(let seed=0;seed<8;seed++){
 let sg=0n,ab=0n,jsg=0n,jab=0n;
 for(const x of R)for(const y of R)for(const z of R){
   const f=BigInt(((7*x+13*y+19*z+seed*(x*y+z))%29)-14);
   sg+=f;ab+=abs(f);
   let s=0n;for(const a of opts(x))for(const b of opts(y))for(const c of opts(z))
     s+=wt(mod(x-a,n))*wt(mod(y-b,n))*wt(mod(z-c,n));
   check(s===125n); jsg+=s*f;jab+=s*abs(f);
 }
 check(jsg===125n*sg);check(jab===125n*ab);
}
// mask=arbitrary original set of bad local Wilson/collar stars. Labels only reveal a radius-1 cap.
for(let mask=0;mask<(1<<n);mask++)for(const x of R){
 if([-2,-1,0,1,2].some(j=>mask&(1<<mod(x+j,n))))continue;
 for(const a of opts(x))for(const j of [-1,0,1])check(!(mask&(1<<mod(a+j,n))));
}
// Offset averaging and ≥K counting on actual cyclic thinnings.
for(const N of [12,16])for(let mask=0;mask<(1<<N);mask++){
 const sites=[0,3,6,9],K=2;
 let bad=0,tot=0,fail=0;
 for(let x=0;x<N;x++)bad+=(mask>>x)&1;
 for(let off=0;off<N;off++){
   const local=sites.reduce((s,x)=>s+((mask>>mod(x+off,N))&1),0);
   tot+=local;if(sites.length-local<K)fail++;
 }
 check(tot===sites.length*bad);check(fail<=2*bad);
}
// Greedy exclusions for a torus of maximum degree 6, checked at endpoint and large scales.
for(let M=168;M<=4096;M++){
 let min=1n;for(let j=0;j<4;j++)min*=BigInt(Math.ceil(M/4)-7*j);
 check(min*4096n>=BigInt(M)**4n);
 const V=BigInt(M);check((V/16n+1n)*32n>2n*V);
}
console.log(`${checks} exact cap-label, thinning and counting checks passed.`);
