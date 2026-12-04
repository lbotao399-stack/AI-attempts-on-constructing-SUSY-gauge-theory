import assert from 'node:assert/strict';
// Finite-field exact algebra of the native AP image formula.
const P=65537,mod=n=>((n%P)+P)%P;
function pow(x,k){if(k<0)return pow(inv(x),-k);let y=1; for(;k;k>>=1,x=mod(x*x))if(k&1)y=mod(y*x);return y;}
function inv(x){assert.notEqual(mod(x),0);return pow(mod(x),P-2);}
const iii=pow(3,(P-1)/4),i2i=inv(2*iii);
let checks=0,fixtures=0,zeroE=0;
const eq=(a,b)=>{assert.equal(mod(a),mod(b));checks++;};
for(const N of [4,8,16,32,64,128]){
 const root=pow(3,(P-1)/(2*N)), zs=Array.from({length:N},(_,i)=>pow(root,2*i+1));
 eq(pow(root,N),P-1);
 for(const w of [1,2,3,9,27])for(const r of [1,2,3,5,7,11,13,17,19,23,31,41,61,127]){
  if(mod(1+pow(r,N))===0 || r===P-1)continue;
  const den=zs.map(z=>mod(w*(r+inv(r)-z-inv(z))));
  if(den.some(x=>x===0))continue;
  fixtures++;if(r===1)zeroE++;
  const cs0=d=>{
    if(r===1)return mod((N-2*d)*inv(4*w));
    return mod((pow(r,d)-pow(r,N-d))*inv(mod(w*(inv(r)-r)))*inv(1+pow(r,N)));
  };
  const cv=d=>{const s=Math.floor(d/N);const k=d-s*N;return mod((s%2?-1:1)*cs0(k));};
  for(let d=-N-1;d<=N+1;d++){
   const d0=mod(d);
   const k=((d%N)+N)%N,s=Math.floor(d/N);
   let F=0,S=0;
   zs.forEach((z,i)=>{const x=mod(pow(z,d)*inv(den[i])); F=mod(F+x); S=mod(S+mod(x*(z-inv(z)))*i2i);});
   F=mod(F*inv(N)); S=mod(S*inv(N));
   eq(F,cv(d));eq(S,(cv(d+1)-cv(d-1))*i2i);
   if(k===0)eq(S,0);
   else eq(S,(s%2?1:-1)*mod(pow(r,k)+pow(r,N-k))*inv(mod(w*(1+pow(r,N))))*i2i);
   eq(cv(-d),cv(d));eq(cv(d+N),-cv(d));
  }
 }
}
console.log({checks,fixtures,zeroE});
