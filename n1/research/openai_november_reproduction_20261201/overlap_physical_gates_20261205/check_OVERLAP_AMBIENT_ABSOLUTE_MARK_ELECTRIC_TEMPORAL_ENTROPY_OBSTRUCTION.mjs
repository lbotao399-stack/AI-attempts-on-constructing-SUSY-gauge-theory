const Q=[[1,0,0,0],[-1,0,0,0],[0,1,0,0],[0,-1,0,0],[0,0,1,0],[0,0,-1,0],[0,0,0,1],[0,0,0,-1]];
const key=x=>x.join(",");
const ix=new Map(Q.map((x,i)=>[key(x),i]));
const mult=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const inv=a=>[a[0],-a[1],-a[2],-a[3]];
let n=0, got=new Set();
for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++)for(let l=0;l<8;l++){
 const A=[Q[i],Q[j],Q[k],Q[l]];
 const B=[A[0],...A.slice(1).map((x,r)=>mult(x,inv(A[r])))];
 const C=B.reduce((out,x,r)=>out.concat([r===0?x:mult(x,out[r-1])]),[]);
 if(A.some((x,r)=>key(x)!==key(C[r])))throw Error("triangular Haar change");
 got.add(B.map(x=>ix.get(key(x))).join(","));n++;
}
if(got.size!==8**4)throw Error("not product Haar bijection");
for(let i=2n;i<=23n;i++)for(let j=1n;j<i;j++)for(let k=2n;k<=19n;k++)for(let l=1n;l<k;l++){
 const c=i*i-j*j,s=2n*i*j,d=i*i+j*j,g=k*k-l*l,t=2n*k*l,e=k*k+l*l;
 const C=c*g+s*t,S=s*g-c*t;
 if(C*C+S*S!==d*d*e*e || (d*e-c*g)-s*t!==d*e-C)throw Error("compact angle exponent split");
 n++;
}
console.log(n+" exact triangular Haar and spherical-angle algebra identities");
