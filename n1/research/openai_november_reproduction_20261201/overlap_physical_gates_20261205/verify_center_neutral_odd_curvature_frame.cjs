// Exact dual curvature frame and propagated polynomial saturation.
let c=0;const ck=b=>{if(!b)throw Error(c);c++};
const V=(i)=>[i%7-3,Math.floor(i/7)%7-3,Math.floor(i/49)%7-3];
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
let deg=0,open=0;
for(let p=0;p<343;p+=2)for(let q=0;q<343;q+=3){
 const a=V(p),b=V(q),e=cross(a,b),D=dot(e,e),z=dot(a,b);
 if(D===0)deg++;else open++;
 const d1=a.map((x,i)=>dot(b,b)*x-z*b[i]),d2=b.map((x,i)=>dot(a,a)*x-z*a[i]);
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)ck(a[i]*d1[j]+b[i]*d2[j]+e[i]*e[j]===(i===j?D:0));
 const row=V((p+2*q)%343),la=V((2*p+q)%343);
 ck(dot(row,d1)*dot(a,la)+dot(row,d2)*dot(b,la)+dot(row,e)*dot(e,la)===D*dot(row,la));
}
ck(deg>0&&open>0);
console.log(c+' exact color-frame saturation tests');
