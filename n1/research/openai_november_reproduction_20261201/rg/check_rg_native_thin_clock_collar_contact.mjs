// Finite-field algebra of the native AP sandwich (not a floating-point estimate).
import assert from 'node:assert/strict';
const P=65537, mod=x=>((x%P)+P)%P;
function pow(x,n){let y=1;for(;n;n>>=1,x=mod(x*x))if(n&1)y=mod(y*x);return y}
const inv=x=>{assert.notEqual(mod(x),0);return pow(mod(x),P-2)};
const I=pow(3,16384), h=inv(2);
const cs=z=>mod((z+inv(z))*h), sn=z=>mod((z-inv(z))*inv(mod(2*I)));
let checks=0, fixtures=0;
const eq=(a,b)=>{assert.equal(mod(a),mod(b));checks++};
for(const N of [4,8,16]){
 const root=pow(3,(P-1)/(2*N)), r=(j)=>pow(root,((j%(2*N))+2*N)%(2*N));
 assert.equal(r(N),P-1);
 for(const mu of [0,1,-1])for(const k of [[0,0,0],[1,0,0],[1,2,3],[N/2,N/2,0]]){
  const zz=k.map(j=>r(2*j)), ss=zz.map(sn);
  const W=mod(mu*inv(N)+zz.reduce((x,z)=>x+1-cs(z),1)); 
  let tab=[];
  for(let j=1;j<2*N;j+=2){
   const co=cs(r(j)),si=sn(r(j)),a=mod(W-co);
   const den=mod(a*a+si*si+ss.reduce((x,s)=>x+s*s,0));
   if(den===0){tab=[];break;}
   tab.push([j,mod(a*inv(den)),mod(si*inv(den)),...ss.map(s=>mod(s*inv(den)))]);
  }
  if(!tab.length)continue;
  fixtures++;
  for(const [j,a,b,...s] of tab){
   const v=tab.find(([j2])=>j2===2*N-j);
   eq(a,v[1]); eq(b,-v[2]); for(let f=0;f<3;f++)eq(s[f],v[3+f]);
  }
  for(let d=-3;d<=3;d++){
   const c=Array.from({length:5},(_,f)=>mod(tab.reduce((s,row)=>s+mod(r(row[0]*d)*row[f+1]),0)));
   eq(c[1],tab.reduce((s,[j,,b])=>s+mod(b*I%P*sn(r(j*d))),0));
   for(const f of [0,2,3,4])eq(c[f],tab.reduce((s,row)=>s+mod(cs(r(row[0]*d))*row[f+1]),0));
   const a=[[0,0,0],[1,0,0],[0,1,0],[1,1,0],[0,0,1],[1,0,1],[0,1,1],[1,1,1]];
   const b=a.map(([x,y,z])=>[x+2,y+1,z]);
   const phase=x=>r(2*k.reduce((sum,v,i)=>sum+v*x[i],0));
   const wA=mod(a.reduce((s,x)=>s+phase(x),0)*inv(a.length));
   const wB=mod(b.reduce((s,x)=>s+inv(phase(x)),0)*inv(b.length));
   for(const z of c){
    const direct=mod(a.reduce((u,x)=>u+b.reduce((v,y)=>v+mod(z*phase(x.map((xi,i)=>xi-y[i]))),0),0)*inv(a.length*b.length));
    eq(direct,mod(mod(z*wA)*wB));
    const directD=mod(a.reduce((u,x)=>u+b.reduce((v,y)=>{
      const dy=x.map((xi,i)=>xi-y[i]);const old=phase(dy);dy[0]++;
      return v+mod(z*(phase(dy)-old));
    },0),0)*inv(a.length*b.length));
    eq(directD,mod(direct*(zz[0]-1)));
   }
  }
 }
}
assert.ok(fixtures>=25); console.log({fixtures, checks});
