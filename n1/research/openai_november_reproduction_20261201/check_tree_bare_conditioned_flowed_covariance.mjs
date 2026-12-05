import assert from 'node:assert/strict';
const Ls=[3,9,27,81],taus=[0.12,0.51,2.2];
let checks=0;const diagnostics=[];
function symbols(L,q,t){
 const H=(L-1)/2, g=(x,y,z)=>4*L*L*(Math.sin(x/2)**2+Math.sin(y/2)**2+Math.sin(z/2)**2);
 const v0=g(q/L,0,0), S=1/v0,F=Math.exp(-t*v0);
 let K=0,rx=0,rxy=0,ry=0;
 for(let a=-H;a<=H;a++)for(let b=-H;b<=H;b++)for(let c=-H;c<=H;c++){
  if(!(a||b||c))continue;
  let k0=2*Math.PI/L, v=g(a*k0+q/L,b*k0,c*k0);
  K+=1/g(a*k0,b*k0,c*k0);
  let h=Math.exp(-t*v),iv=1/v;
  rx+=iv;rxy+=h*iv;ry+=h*h*iv;
 }
 const X=S+rx,Y=F*F*S+ry, XY=F*S+rxy;
 // Stable conditioned variance without subtracting large common pole values.
 const V=F*F*S*(rx/X)+ry-2*F*(S/X)*rxy-rxy*rxy/X;
 const model=F*F*S*K/(S+K);
 return {V,X,Y,XY,model,K,S};
}
for(const L of Ls)for(const a of [0,0.25,0.5,0.75,1])for(const t of taus){
 const M=Math.max(9,Math.ceil(2*Math.PI*L**a)),q=2*Math.PI/M;
 const {V,X,Y,XY,model,K,S}=symbols(L,q,t);
 assert(V>=0&&V<=Y);checks++;
 assert(Math.abs(V-(Y-XY*XY/X))<1e-9);checks++;
 assert(Math.abs(V-model)<1);checks++;
 assert(Math.abs(V/Y-K/(S+K))<=2/S);checks++;
 if(t===taus[0]&&L===Ls.at(-1))diagnostics.push({L,q,relative:V/Y,crossRatio:(XY*XY/X)/Y});
}
console.log({checks,diagnostics});
