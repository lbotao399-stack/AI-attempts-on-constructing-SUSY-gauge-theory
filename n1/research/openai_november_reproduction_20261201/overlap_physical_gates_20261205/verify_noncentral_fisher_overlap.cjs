// Integer verification of the shared-shift overlap/variance inequality in Q8.
const basis=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]],G=[...basis,...basis.map(a=>a.map(x=>-x))];
function mul([a,b,c,d],[e,f,g,h]){return [a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e]}
const norm=x=>x.reduce((s,v)=>s+v*v,0),sub=(a,b)=>a.map((x,i)=>x-b[i]);
const index=a=>G.findIndex(v=>v.every((x,i)=>x===a[i]));
let count=0;const ck=b=>{if(!b)throw Error(count);count++};
for(let k=0;k<4021;k++){
 const w=G.map((a,i)=>(17*k*(i+2)+i*i+k%29)%23),z=w.reduce((s,x)=>s+x,0);
 const v=[k%9-4,k%4-2,k%7-3,k%11-5],m=[0,0,0,0];
 for(let g=0;g<8;g++){const a=mul(G[g],v);for(let i=0;i<4;i++)m[i]+=w[g]*a[i];}
 for(const h of G){
  const oh=G.reduce((s,g,i)=>s+Math.min(w[i],w[index(mul(g,h))]),0);
  const delta=norm(sub(mul(h,v),v));
  ck(z*oh*delta<=4*(z*z*norm(v)-norm(m)));
 }
}
console.log(count+' exact shared-overlap variance checks');
