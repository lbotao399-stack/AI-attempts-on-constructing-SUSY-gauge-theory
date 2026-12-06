// Exact replay over three fields; verify all polynomial coefficients of the native Haar–Stein identity through order 10.
let checks=0;
for (const P of [1009,1013,1019]){
 const m=x=>((x%P)+P)%P, inv=x=>{let z=1,y=m(x),n=P-2;while(n){if(n&1)z=m(z*y);y=m(y*y);n>>=1;}return z;};
 const e=(i)=>Array.from({length:4},(_,j)=>+(j===i)), add=(u,v)=>u.map((x,i)=>x+v[i]), exp=(u,i,k=1)=>{const v=[...u];v[i]+=k;return v;};
 const mom=(u)=>{if(u.some(x=>x%2))return 0;let n=u.reduce((a,x)=>a+x,0)/2,y=1;for(const x of u) for(let t=1;t<x;t+=2)y=m(y*t);for(let t=0;t<n;t++)y=m(y*inv(4+2*t));return y;};
 const eps=(a,b,c)=>a===b||a===c||b===c?0:((b-a+3)%3===1?1:-1);
 // X_a is the left quaternionic derivative exp(t e_a)*V.
 const X=(a,terms)=>terms.flatMap(([c,u])=>{
    const out=[];
    if(u[0])out.push([-c*u[0],exp(exp(u,0,-1),a+1)]);
    if(u[a+1])out.push([c*u[a+1],exp(exp(u,a+1,-1),0)]);
    for(let b=0;b<3;b++)for(let k=0;k<3;k++)if(u[b+1]&&eps(a,k,b))out.push([c*u[b+1]*eps(a,k,b),exp(exp(u,b+1,-1),k+1)]);
    return out;
 });
 const int=(terms,k)=>{if(k<0)return 0;let f=1;for(let i=2;i<=k;i++)f=m(f*i);return m(inv(f)*terms.reduce((z,[c,u])=>m(z+c*mom(exp(u,0,k))),0));};
 for(let i=0;i<=3;i++)for(let j=0;j<=3;j++)for(let k=0;k<=3;k++)for(let l=0;l<=3;l++){
  const u=add(add(e(i),e(j)),add(e(k),e(l))), aa=[[1,u]];
  for(let a=0;a<3;a++)for(let b=a;b<3;b++)for(let n=0;n<=10;n++){
    const lhs=int([[1,exp(exp(u,a+1),b+1)]],n-2);
    const rhs=m((a===b?int([[1,exp(u,0)]],n-1):0)+inv(2)*m(int(X(b,X(a,aa)),n)+int(X(a,X(b,aa)),n)));
    if(lhs!==rhs)throw Error("quadratic");
    checks++;
  }
  for(let a=0;a<3;a++)for(let n=0;n<=10;n++){
    const lhs=int([[1,exp(exp(u,0),a+1)]],n-2);
    const der=X(a,aa), rhs=m(int(der.map(([c,u])=>[c,exp(u,0)]),n-1)-int(der,n));
    if(lhs!==rhs)throw Error("cross");
    checks++;
  }
 }
 // Moving-pivot algebra: choose rational parametrizations of the unit-quaternion s axis.
 for(const k of [2,3,5,6,7])for(let t=1;t<32;t++){
   if(!m(1+t*t))continue;
   const s=m((1-t*t)*inv(1+t*t)),r=m(2*t*inv(1+t*t));
   const a=k-1,h2=m((a+s)*(a+s)+r*r);if(!h2)continue;
   // Im((a+conj(B))*B) for unit B=(s,r).
   for(const sign of [-1,1]){
      const measured=m((a+s)*((a+s)*sign*r-sign*r*s)*inv(h2));
      const predicted=m(a*(a+s)*sign*r*inv(a*a+2*a*s+1));
      if(measured!==predicted)throw Error("moving pivot");
      checks++;
   }
 }
}
console.log(checks+" exact modular regression checks passed");