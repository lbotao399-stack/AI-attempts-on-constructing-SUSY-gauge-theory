const p=1009,md=x=>(x%p+p)%p;
const iv=x=>{if(!md(x))throw Error('zero inverse');let a=md(x),r=1;for(let k=p-2;k;k>>=1,a=md(a*a))if(k&1)r=md(r*a);return r;};
const dot=(a,b)=>md(a.reduce((s,x,i)=>s+x*b[i],0));
const cross=([a,b,c],[d,e,f])=>[md(b*f-c*e),md(c*d-a*f),md(a*e-b*d)];
const cj=a=>[a[0],...a.slice(1).map(x=>md(-x))];
const M=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(md);
const quat=(a,b,c)=>{let q=md(a*a+b*b+c*c),z=iv(1+q);return [1-q,2*a,2*b,2*c].map(x=>md(x*z));};
const ax=(r,j)=>quat(...[0,1,2].map(i=>i===j?r:0));
let checks=0;const ok=x=>{if(!x)throw Error("exact "+checks);++checks;};
for(let i=0;i<23;i++)for(let j=0;j<23;j++)for(let k=0;k<3;k++){
 let u,v,h;
 try{u=quat(i,j,i+j);v=quat(i+1,j+1,i+2*j);h=ax(1+(i+j)%13,k);}catch{continue;}
 const a=u.slice(1),b=v.slice(1),w=md(2*h[k+1]**2),s=md(2*h[0]*h[k+1]);
 const Q=md(w*(dot(a,b)-a[k]*b[k])),L=md(s*cross(a,b)[k]);
 const zero=M(u,cj(v))[0],plus=M(M(M(u,h),cj(v)),cj(h))[0],minus=M(M(M(u,cj(h)),cj(v)),h)[0];
 ok(md(zero-plus)===md(Q+L));ok(md(zero-minus)===md(Q-L));
 const X=quat(1,2,3),Y=quat(3,2,1);
 const H=[1,0,0,0],Hp=M(H,h),q1=M(H,X),q2=M(Hp,Y);
 ok(dot(M(cj(q1),q2),M(M(cj(X),h),Y))===1);
 ok(dot(M(cj(Hp),q2),Y)===1);
}
for(let s=1;s<=22;s++)for(let t=1;t<=35;t++){
 const N=12,E=Array.from({length:N},(_,i)=>(s*i*i+t*i)%31),w=Array.from({length:N},(_,i)=>(s*i+7*t)%42);
 const good=E.map((v,i)=>E[(i+1)%N]>v&&E[(i+N-1)%N]>v);
 let ov=0,bad=0;
 for(let i=0;i<N;i++){let j=(i+1)%N;ok(!(good[i]&&good[j]));ov+=Math.min(w[i],w[j]);if(!good[i])bad+=w[i];}
 ok(ov<=2*bad);
}
console.log(checks+" exact native pulse action, axial inverse, and accepted-overlap checks");
