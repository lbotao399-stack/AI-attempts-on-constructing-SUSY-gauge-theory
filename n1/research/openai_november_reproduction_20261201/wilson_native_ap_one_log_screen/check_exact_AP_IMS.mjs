const P=1009,m=x=>((x%P)+P)%P;
function inv(x){for(let j=1;j<P;j++)if(m(x*j)===1)return j;throw Error("not a unit");}
const dot=(u,v)=>m(u.reduce((s,a,j)=>s+a*v[j],0)),sc=(u,c)=>u.map(x=>m(x*c)),sub=(u,v)=>u.map((x,j)=>m(x-v[j]));
const sq=x=>m(x*x),e=(u,v)=>dot(sub(u,v),sub(u,v));
function frame(t){const i=inv(m(1+t*t));return [m(2*t*i),m((1-t*t)*i)];}
let n=0;function ok(x){if(!x)throw Error("test "+n);n++;}
for(let r=1;r<=92;r++)for(let s=2;s<=91;s++){
 if(!m(1+r*r)||!m(1+s*s))continue;
 const a=frame(r),b=frame(s),u=[r*r,s,88+r-s],v=[s*s,11*r,r+s];
 for(const y of [v,[v[1],-v[0],v[2]],v.map(q=>-q),[-v[1],v[2],v[0]]]){
  ok(dot(a,a)===1&&dot(b,b)===1);
  const A=a.reduce((z,x,i)=>z+e(sc(u,x),sc(y,b[i])),0);
  ok(m(A-e(u,y))===m(dot(u,y)*e(a,b)));
 }
}
return n;