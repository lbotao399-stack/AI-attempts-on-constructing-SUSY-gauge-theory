// Exact two-arc midpoint averages, polynomial band, and signed temporal Gram.
const ck=(ok)=>{if(!ok)throw Error("AP band check");n++};let n=0;
const pow=(x,j)=>x**BigInt(j);
for(let N=12;N<=45;N++)for(let h=1;2*h<Math.floor(N/2);h++)
for(let a=2n;a<=7n;a++)for(let b=1n;b<=a;b++){
 const d=Math.floor(N/2), cv=j=>pow(b,j)*pow(a,N-j)+pow(a,j)*pow(b,N-j);
 const c0=cv(d), c1=cv(d-h)+cv(d+h), c2=cv(d-2*h)+cv(d+2*h);
 const P=pow(a,h),R=pow(b,h),D=2n*P*R,X=(P-R)**2n;
 ck(c1*D===2n*c0*(D+X));ck(c2*D**2n===2n*c0*(D**2n+4n*D*X+2n*X**2n));
 const band=(X-D)*(2n*D-X), contrast=-c2+10n*c1-26n*c0; // 4 Q for l=1,u=2
 ck(contrast*D**2n===4n*c0*band);
 ck(4n*band<=D**2n);
 if(X<=D||X>=2n*D)ck(contrast<=0n);else ck(contrast>0n);
 const direct=cv(2)+3n*cv(4)+cv(6)-2n*cv(3)-2n*cv(5); // w=(1,-1,1) at 1,2,3
 const C=pow(a,2)*b-a*pow(b,2)+pow(b,3), E=pow(b,2)*a-b*pow(a,2)+pow(a,3);
 ck(direct===pow(a,N-6)*C**2n+pow(b,N-6)*E**2n);
 const shifted=cv(2)-2n*cv(3)+cv(4);
 ck(shifted===pow(a,N-4)*(a*b-b*b)**2n+pow(b,N-4)*(a*b-a*a)**2n);
 if(a===b)ck(shifted===0n);else ck(shifted>0n);
}
console.log(n+" exact native AP parity, dynamic-band and temporal-smear checks");