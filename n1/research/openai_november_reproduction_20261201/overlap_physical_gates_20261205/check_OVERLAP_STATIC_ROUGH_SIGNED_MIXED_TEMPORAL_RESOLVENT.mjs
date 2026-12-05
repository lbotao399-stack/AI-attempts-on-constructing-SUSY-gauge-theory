const P=65537n,mod=x=>(x%P+P)%P;
const pow=(x,n)=>{let y=1n;for(;n;n>>=1n,x=mod(x*x))if(n&1n)y=mod(y*x);return y};const inv=x=>pow(mod(x),P-2n);
let count=0;
for(let N=4n;N<=128n;N*=2n)for(let twist=1n;twist<=8n;twist++){
 const z0=pow(3n,twist),omega=pow(z0,N),w=pow(3n,(P-1n)/N);
 if(omega===1n)continue;
 const mesh=Array.from({length:Number(N)},(_,j)=>mod(z0*pow(w,BigInt(j))));
 for(let q=1n;q<=20n;q++){
  const rp=inv(q),rm=mod(-q),b=mod((q-inv(q))*inv(2n));
  if(pow(rp,N)===omega||pow(rm,N)===omega||rp===rm)continue;
  const form=(r,d)=>mod((d===0n?pow(r,N-1n):omega*pow(r,d-1n))*inv(omega-pow(r,N)));
  for(let d=0n;d<N;d++){
   let sum=0n;
   for(const z of mesh){
    const val=mod(b+(z-inv(z))*inv(2n));
    if(val===0n)throw Error("pole");
    sum=mod(sum+pow(z,d)*inv(val));
   }
   const a=mod(sum*inv(N)),ref=mod(2n*inv(rp-rm)*(rp*form(rp,d)-rm*form(rm,d)));
   if(a!==ref)throw Error("literal twisted coefficient");
   count++;
  }
 }
}
console.log(count+" exact twisted scalar mixed-temporal identities");
