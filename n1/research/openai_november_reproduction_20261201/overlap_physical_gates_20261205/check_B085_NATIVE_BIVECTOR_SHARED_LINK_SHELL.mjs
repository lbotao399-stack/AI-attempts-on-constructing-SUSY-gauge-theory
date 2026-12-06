const X=[];
for(let i=0;i<3;i++)for(const s of [-1,1])X.push([76,[0,1,2].map(j=>i===j?5*s:0)]);
for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)for(const s of [-1,1])for(const t of [-1,1])X.push([125,[0,1,2].map(k=>k===i?3*s:k===j?4*t:0)]);
const E=(f)=>X.reduce((s,[w,x])=>s+w*f(x),0);
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const cr=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const basis=[0,1,2].map(i=>[0,1,2].map(j=>+(i===j)));
let n=0;const test=b=>{if(!b)throw Error(n);n++};
for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  test(3*E(x=>x[i]*x[j])===25*+(i===j)*E(()=>1));
  for(let k=0;k<3;k++)for(let l=0;l<3;l++)test(15*E(x=>x[i]*x[j]*x[k]*x[l])===625*E(()=>1)*(+(i===j&&k===l)+ +(i===k&&j===l)+ +(i===l&&j===k)));
}
for(let s=0;s<6000;s++){
 const b0=[3,4,5,0][s%4], b1=[4,3,0,5][s%4], bp0=[4,5,0,3][s%4],bp1=[3,0,5,4][s%4];
 const u=basis[s%3].map(q=>q*b1),v=basis[(s+1)%3].map(q=>q*bp1),a=s%2?3:4,r=s%2?4:3;
 const L=x=>cr(u,x).map((q,k)=>b0*x[k]-q),M=x=>cr(v,x).map((q,k)=>bp0*x[k]-q);
 const q=x=>L(x).map((z,k)=>5*a*u[k]+r*z),qp=x=>M(x).map((z,k)=>5*a*v[k]+r*z);
 test(basis.reduce((j,e)=>j+dot(L(e),L(e)),0)===75-dot(u,u));
 for(let d=0;d<3;d++){
  const G=(y,z,x)=>basis.reduce((m,_,i)=>m+basis.reduce((v,_,j)=>v+y[i]*z[j]*((s*(i+1)+3*i*j)%13-6+(d===1?(i-2*j+2)*x[(i+j)%3]:0)+(d===2?(2*i+j-1)*x[(i+j)%3]*x[(i+2*j)%3]:0)),0),0);
  const lhs=3*E(x=>G(q(x),qp(x),x));
  let rhs=75*a*a*E(x=>G(u,v,x));
  for(let i=0;i<3;i++){
   const l=L(basis[i]),m=M(basis[i]);
   rhs+=E(x=>25*r*r*G(l,m,x)+15*a*r*x[i]*(G(u,m,x)+G(l,v,x)));
   for(let j=0;j<3;j++)rhs+=E(x=>r*r*(3*x[i]*x[j]-25*+(i===j))*G(l,M(basis[j]),x));
   if(d!==1)test(E(x=>x[i]*G(basis[i],basis[(i+1)%3],x))===0);
  }
  test(lhs===rhs);
 }
}
console.log(n+" exact native quaternion shell projection checks");