// Exact finite-field coefficient replay only; no native angular differentiation is simulated.
const P=1009,m=x=>(x%P+P)%P;
const power=(x,k)=>{let a=1;for(;k;k>>=1,x=m(x*x))if(k&1)a=m(a*x);return a};
const inv=x=>power(x,P-2),add=(a,b)=>a.map((x,i)=>m(x+b[i])),scale=(k,a)=>a.map(x=>m(k*x)),sum=xs=>xs.reduce(add,[0,0,0]),minus=(a,b)=>add(a,scale(-1,b)),dot=(a,b)=>m(a.reduce((s,x,i)=>s+x*b[i],0)),cross=([a,b,c],[x,y,z])=>[m(b*z-c*y),m(c*x-a*z),m(a*y-b*x)];
const mul=([a,b],[c,d])=>[m(a*c-dot(b,d)),sum([scale(a,d),scale(c,b),cross(b,d)])];
const unit=v=>{let t=dot(v,v);if(m(t+1)===0)return null;let d=inv(1+t);return [m((1-t)*d),scale(2*d,v)]};
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
let count=0;const check=x=>{if(!x)throw Error("identity "+count);count++};
for(let k=1;k<241;k++){
 const qu=unit([k+1,0,0]),du=unit([k+8,k+2,0]);
 const st=[unit([k,1,2]),unit([3,k+1,1]),unit([1,4,k+2])];
 if(!qu||!du||st.some(x=>!x))continue;
 const [x,[r]]=qu,[d,b]=du,xi=[m(2*d),m(2*b[0]),m(2*b[1])];
 // Separate rational sphere parameterization for xi.
 const v=[k+4,2,k+2],den=m(1+m(v[0]*v[0]+v[1]*v[1]));if(!den)continue;
 const y=inv(den);xi[0]=m(2*v[0]*y);xi[1]=m(2*v[1]*y);xi[2]=m((1-v[0]*v[0]-v[1]*v[1])*y);
 check(dot(xi,xi)===1&&m(x*x+r*r)===1);
 const staples=st.flatMap(([a,b])=>[[a,b],[a,scale(-1,b)]]);check(eq(sum(staples.map(x=>x[1])),[0,0,0]));
 let full=0,common=0,contrast=0,literalDipole=0,reducedDipole=0;
 const marks=staples.map((_,i)=>[m(k*(i+3)),m(7*i+k),m(k+2*i*i)]);
 const mean=scale(inv(6),sum(marks)),u=marks.map(z=>minus(z,mean));check(eq(sum(u),[0,0,0]));
 for(let i=0;i<6;i++){
   const [a,b]=staples[i], [A,B]=mul([x,scale(-r,xi)],[a,b]);
   for(let j=0;j<3;j++){const e=[+(j===0),+(j===1),+(j===2)];check(mul([0,scale(-1,e)],[A,B])[0]===B[j]);}
   full=m(full+2*A*dot(B,marks[i]));common=m(common+2*dot(B,mean)+2*(A-1)*dot(B,mean));contrast=m(contrast+2*A*dot(B,u[i]));
   const h=sum([scale(-a*a,xi),scale(-a,cross(xi,b)),scale(dot(xi,b),b)]);
   literalDipole=m(literalDipole+2*x*r*dot(h,u[i]));
   reducedDipole=m(reducedDipole+2*x*r*dot(add(h,xi),u[i]));
 }
 check(full===m(common+contrast));check(literalDipole===reducedDipole);
}
console.log(count+" exact quaternion force and contrast identities");
