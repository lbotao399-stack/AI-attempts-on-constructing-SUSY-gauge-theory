// Fixed-integer replay for original-density shift/mix and nodal difference.
const abs=x=>x<0n?-x:x;
const sum=xs=>xs.reduce((a,b)=>a+b,0n);
let checks=0;
const ck=(x,msg)=>{if(!x)throw Error(msg+" "+checks);checks++};
const d=9;
const mod=i=>((i%d)+d)%d;
const ij=Array.from({length:d*d},(_,i)=>[Math.floor(i/d),i%d]);
for(let key=0;key<252;key++){
 const W=ij.map(([i,j])=>BigInt((i*i+j*j+3*i*j+13*key)%(5+key%11)));
 const n=ij.map(([i,j])=>BigInt((i*j+i*i+j+key*i+17*key)%23-11));
 const f=W.map((w,k)=>w*abs(n[k]));
 const idx=(i,j)=>mod(i)*d+mod(j);
 const shift=(s,t)=>ij.map(([i,j])=>f[idx(i+s,j+t)]);
 const variation=(s,t)=>sum(shift(s,t).map((v,k)=>abs(v-f[k])));
 const vx=variation(1,0),vy=variation(0,1);
 for(let s=-3;s<=3;s++)for(let t=-3;t<=3;t++){
  ck(variation(s,t)<=BigInt(Math.abs(s))*vx+BigInt(Math.abs(t))*vy,"ordered translation bound");
 }
 for(let a=0;a<3;a++){
  const atoms=[[-2-a,1,3n],[0,1+a,4n],[3,2-a,7n],[-1,0,5n]];
  const D=sum(atoms.map(x=>x[2]));
  let bound=sum(atoms.map(([s,t,w])=>w*(BigInt(Math.abs(s))*vx+BigInt(Math.abs(t))*vy)));
  const m=ij.map(([i,j])=>sum(atoms.map(([s,t,w])=>w*f[idx(i+s,j+t)])));
  let eps=m.map((v,k)=>v-D*f[k]);
  ck(sum(eps)===0n,"preserved mass");
  ck(sum(eps.map(abs))<=bound,"weighted jitter variation");
  const event=eps.map((v,k)=>((k*k+key*3+a)%7<=2)?v:0n);
  ck(2n*abs(sum(event))<=bound,"marked probability half-TV factor");
 }
 for(const [i,j] of ij){
  const k=idx(i,j),l=idx(i+1,j);
  ck(abs(f[l]-f[k])<=W[l]*abs(n[l]-n[k])+abs(n[k])*abs(W[l]-W[k]),"raw nodal product");
 }
}
console.log(checks+" exact checks (Haar shifts, anisotropic jitter, nodal products)");
